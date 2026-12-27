import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s35591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 810731501045317656) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 1135002771931398190) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 7969669054559328321544) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520455) (lf 864780748853870616) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238057828838834188) (lf 7527055295275178770462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 900825486107148352) (lf 59928820162573) (lf 59928820162573)) (node (lf 110620845065368920025317422) (lf 747678904554356756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 819750794189783086) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 864790095776448564) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037532) (lf 1062963868517138464) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 18143619768329) (lf 112161125695564) (lf 18143619768329) (lf 18143619768329)) (node (lf 499739) (lf 7527172396562072010796) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 1130522264866586662) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 1153052358839484472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 7896071238244798824472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052487) (lf 900818886755680308) (lf 14430052487) (lf 14430052487)) (node (lf 16577781927) (lf 9076536749378697986056) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 810734798842003486) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 7896026205547059920926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697860) (lf 1135012667536048192) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584161873) (lf 1044917583901622294) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220755) (lf 819754099167117364) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855654) (lf 963880282695057480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 1130531059349127182) (lf 16577650839) (lf 16577650839)) (node (lf 17249042656) (lf 140753326932000) (lf 17249042656) (lf 17249042656))) (node (node (lf 84628054252200188107210772) (lf 6346391613663047041048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065187498) (lf 963864885774172204) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944727638820388896) (lf 140754334187576) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195187) (lf 8707908152260916215888) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 1134990677303214104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 1135006070466281524) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 98967322124340) (lf 13758734477) (lf 13758734477)) (node (lf 167130062766124) (lf 918821190637289502) (lf 167130062766124) (lf 167130062766124)) (node (lf 62128917192783) (lf 112157702864972) (lf 62128917192783) (lf 62128917192783)) (node (lf 974963) (lf 9076770944255903072278) (lf 974963) (lf 974963))) (node (node (lf 30238650327059) (lf 100066497511478) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 6641611587432091074604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 1130504671606538262) (lf 123709622509769) (lf 123709622509769)) (node (lf 3482023) (lf 1153035864822644772) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850667656) (lf 900812294651969560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 819750794927980590) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 140754334384208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 9003074085033454960744) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 92369580851230) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 8265060179407863906358) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413930598572) (lf 1062927584633028622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 819749701456150572) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 1130484879457419272) (lf 1728659) (lf 1728659)) (node (lf 7986913337) (lf 1107976775717404704) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532435) (lf 1008911880586788928) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 9297969755648862617644) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 138004682096672) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 1153051258119880742) (lf 3277077) (lf 3277077))) (node (node (lf 104464276177038) (lf 774702706307989528) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 900815590502498350) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 140754334613612) (lf 7047258149) (lf 7047258149)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9297969744653746339864) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 819754093462863924) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1153003977105915912) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 89620398850072) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 783713204097630238) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 8265060184905422045248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040935598) (lf 972858889278324756) (lf 16040935598) (lf 16040935598))) (node (node (lf 14161191059) (lf 918829986596020270) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 900819992307105846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130531059214909452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088509751603462204) (lf 1044953867785797664) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 48929945346057) (lf 117653516173379) (lf 48929945346057) (lf 48929945346057)) (node (lf 417819) (lf 900814490990870572) (lf 417819) (lf 417819)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 7527172385566955733016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15436677254) (lf 918833285265195060) (lf 15436677254) (lf 15436677254)) (node (lf 7584161865) (lf 7969876220142187741192) (lf 7584161865) (lf 7584161865))) (node (node (lf 1206988890263601156) (lf 900806791725080606) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458746023) (lf 7379562407478526738462) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062963875027648652) (lf 9298077857433082495048) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662515) (lf 7674584207470803320854) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253525) (lf 918833285130903604) (lf 1253525) (lf 1253525)) (node (lf 101717107957927) (lf 963882481718313036) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1130485979774369812) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 140753998102560) (lf 17248813248) (lf 17248813248))) (node (node (lf 101715094462613) (lf 7084261376612771282968) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 1135001672419770412) (lf 8389140541) (lf 8389140541)) (node (lf 141302345441489) (lf 1130531062973005892) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 9076861048134287851600) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1008889886931681304) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270277) (lf 7896071254737473241142) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 9076861008551869251592) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 117659019165763) (lf 1171471) (lf 1171471)) (node (lf 167133284139052) (lf 9298077834343338311710) (lf 167133284139052) (lf 167133284139052)) (node (lf 62128917192777) (lf 1008918474234003532) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 9076861016248450646038) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1008906383028650038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1130533258909286422) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 9076861023945032040484) (lf 3211529) (lf 3211529))) (node (node (lf 12617678988) (lf 1008898685709058072) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 9297978763947629002798) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130537661385048152) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 1153055660595642472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 7084324430306089467934) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 1008906378532208694) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413527748780) (lf 7969741115451901263886) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 963864889532268588) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352149) (lf 1130504670667014152) (lf 14564352149) (lf 14564352149)) (node (lf 7852597337) (lf 1071957873766367264) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782210711) (lf 1135012667535679552) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 819749695416352812) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 8560226100085774745656) (lf 3490073) (lf 3490073))) (node (node (lf 999903581552427150) (lf 7084333434206809341976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592313) (lf 8265060175009817395246) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 140754334629998) (lf 7852564549) (lf 7852564549)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 819738700300075032) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 7379562419573154644020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 882780298318970888) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490266249) (lf 1008889885857701912) (lf 13490266249) (lf 13490266249)) (node (lf 1062944631225090188) (lf 7379508364282998194206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 1008911876090347584) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946257) (lf 7969822183543728963604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1135007172930797622) (lf 1499191) (lf 1499191)) (node (lf 14967054551) (lf 1130538755796418572) (lf 14967054551) (lf 14967054551)) (node (lf 1153060609606910140) (lf 140751984590880) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 48930482233365) (lf 1008923970718318659) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1130517868027969592) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 918817892102406168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 9298077846437966217268) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542568) (lf 1153029265873731592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11610988683) (lf 963857187447791646) (lf 11610988683) (lf 11610988683)) (node (lf 1071952929991475342) (lf 8265006123018195828766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407095822) (lf 1135017065582280776) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 7852564533) (lf 7969822184643240591382) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220741) (lf 1008905283517022260) (lf 1220741) (lf 1220741)) (node (lf 135802102669479) (lf 123156577386574) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1130517865612050452) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 1153022670682914852) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007063) (lf 7895918115857467949080) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 810743595673223214) (lf 12953559221) (lf 12953559221)) (node (lf 140752589619408) (lf 1130538759554515012) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359035) (lf 8781695132953935151192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 783718704742776862) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638077641) (lf 7527172402059630149686) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 936825693675978764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 138549740404803) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717953587) (lf 1134993975838097438) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 123152819290190) (lf 123709085556937) (lf 123709085556937)) (node (lf 135805928259798) (lf 936838887815544864) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118207768879251) (lf 100063074869302) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 6715425585324827770924) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 140754333909014) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 9076626837863919976486) (lf 3178765) (lf 3178765))) (node (node (lf 12617678988) (lf 6641602569237720039448) (lf 12617678988) (lf 12617678988)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 9076897092324469669996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 92369177829400) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7895981169550786134046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 9076861011850404134926) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026907785) (lf 1008900885470511148) (lf 14026907785) (lf 14026907785)) (node (lf 93089501971846011145191444) (lf 819750800967778350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564237461) (lf 1130531058946473992) (lf 14564237461) (lf 14564237461)) (node (lf 1693418338862825528) (lf 972885277557686304) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026205551489900690) (lf 963880277192015939) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 9297978762848117375020) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 1153035866164822072) (lf 3440927) (lf 3440927))) (node (node (lf 53330676293657) (lf 7895990173451506008088) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568160) (lf 1008901980485697582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 5534689829625983565832) (lf 16443580645) (lf 16443580645)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 9297978751853001097240) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 1062924286098145288) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 7084369466302363254814) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 963875880890449984) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211025) (lf 828744798566613014) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268876947) (lf 95665028358190) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508503) (lf 105564391473216) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650899) (lf 1130494775464869902) (lf 16577650899) (lf 16577650899)) (node (lf 210014640521278) (lf 140753058463776) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31338296188937) (lf 1135030259721961539) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056383) (lf 1008900880974069804) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130534360702631992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 1153055658179723332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 9298077831044803428376) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 963869283820683316) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108407095464) (lf 8560262102494514708488) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11610988677) (lf 1134996726899245086) (lf 11610988677) (lf 11610988677)) (node (lf 4362461229) (lf 900806792127774750) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412365) (lf 9298167929425630068808) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664461493) (lf 1153035863883120662) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044108140551) (lf 1135006073083625524) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322663) (lf 1135024765116842070) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 140754333892628) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 8707800041680603316260) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 774711505085366296) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1130533262801600592) (lf 827459) (lf 827459)) (node (lf 3522875) (lf 1153051261475323992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 918826693564137502) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638012041) (lf 900819988549009462) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 1153040261258608652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593105864873598982) (lf 819749693805658147) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12282388627) (lf 1008893185466564638) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 1135024762163953750) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805122822326) (lf 140748494503968) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615582834823) (lf 900825483422752832) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 810742496161595436) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 138002668584992) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 9002983976757023670310) (lf 3162383) (lf 3162383))) (node (node (lf 86441664234464075638292494) (lf 7527046284777389129752) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516127) (lf 7527172397661583638574) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 1153056760509939822) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205143286557491204) (lf 783709902542848024) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 6641611579735509680158) (lf 59926403964965) (lf 59926403964965)) (node (lf 128656552321162) (lf 7527172407557188288576) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449960495) (lf 7969669061156398088212) (lf 7449960495) (lf 7449960495))) (node (node (lf 13959807116) (lf 1135001675037114412) (lf 13959807116) (lf 13959807116)) (node (lf 134702591025331) (lf 963865989043896366) (lf 134702591025331) (lf 134702591025331)) (node (lf 118761350267028) (lf 1130538755527983112) (lf 118761350267028) (lf 118761350267028)) (node (lf 2072827) (lf 1107993268392067104) (lf 2072827) (lf 2072827))) (node (node (lf 18143619768341) (lf 112155421147171) (lf 18143619768341) (lf 18143619768341)) (node (lf 833265998702641304) (lf 7896071249239915102252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794719) (lf 140754334023716) (lf 794719) (lf 794719)) (node (lf 3211553) (lf 1153049060304551992) (lf 3211553) (lf 3211553))) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 963865985285799982) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8707538817509052563464) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 864774695835664408) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125925) (lf 783713201815928862) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9298059838636526469184) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935654) (lf 828743699054985236) (lf 16040935654) (lf 16040935654))) (node (node (lf 3422740499) (lf 864786790262095907) (lf 3422740499) (lf 3422740499)) (node (lf 103915996881045) (lf 963869287578779700) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 1130504670935449612) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585663037500) (lf 1071971067906097184) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 31338296188951) (lf 112157702848579) (lf 31338296188951) (lf 31338296188951)) (node (lf 516147) (lf 900814488709169196) (lf 516147) (lf 516147)) (node (lf 778319) (lf 1130531060959739942) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 1153055657374416952) (lf 3260709) (lf 3260709)))) (node (node (node (lf 729663413244969092) (lf 3309929) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412526037914533249156) (lf 8265006119719660945432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503908999) (lf 8265042163909842763828) (lf 15503908999) (lf 15503908999)) (node (lf 1892519) (lf 7969822176946659196936) (lf 1892519) (lf 1892519))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 8264961087021922041886) (lf 96218744414351) (lf 96218744414351)) (node (lf 936861435992506508) (lf 918844280381472840) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992464) (lf 1062931982679539734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 864790088998453300) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 1008916278968844360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1130533258372415502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042624) (lf 1108016358136594464) (lf 17249042624) (lf 17249042624))) (node (node (lf 84628054252200188107210760) (lf 6420178589958019465240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 1130517868833275972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 9076843033735778336848) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8265105198911463276568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7379562420672666271798) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1153049057083326472) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 100066833752118) (lf 11610988677) (lf 11610988677)) (node (lf 1369155863667130412) (lf 7896125284738862252062) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 53331750395977) (lf 1135019264605536332) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 1153040261929697302) (lf 974951) (lf 974951))) (node (node (lf 47832447049751) (lf 963870381587218467) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7084333445201925619756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 1130511268676403222) (lf 123709622509721) (lf 123709622509721)) (node (lf 3547567) (lf 8560262117887677497380) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 918826693161484312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2072765) (lf 7896026214343152943150) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 9076861061328427384936) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 918834387058524214) (lf 119310502109321) (lf 119310502109321)) (node (lf 1067481769849749676) (lf 1071934784021987342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745353871) (lf 900814488306475052) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 864785697729937452) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 882806686598234144) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782145171) (lf 1008911876090257472) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 7084369473998944649260) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 138005219033120) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 9076897053841562697766) (lf 3162391) (lf 3162391))) (node (node (lf 122056462221454) (lf 9297933715856727310360) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292319) (lf 9298059828740921819182) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1130537662861443182) (lf 7852630117) (lf 7852630117)) (lf 3408207)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 7084369463003828371480) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150469) (lf 8264961099116549947444) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986864231) (lf 738665108095631368) (lf 7986864231) (lf 7986864231))) (node (node (lf 92919001325701) (lf 83568118751256) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 9297942726354516951070) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 918839884616663104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902830) (lf 1062930883167911956) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 95668451000366) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 963870387090407478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856315822102) (lf 1130533258238197772) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141304224719085) (lf 1062968266563715104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846103) (lf 123151745400899) (lf 48932092846103) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 9298059827641410191404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 1130538757541249062) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 8560262135479863541828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 8265042148516679974936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126458200129670) (lf 7896125296833490157620) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282160193960349040712) (lf 8560172030501967134728) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1207006482449645572) (lf 918823944785068062) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 963880277192065096) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880275) (lf 7969741119849947774998) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 98966985883700) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 1008918477992099916) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 137998641659924) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 7674593222366639472676) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119307280507029) (lf 7379409281792660979736) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 7084360467899201519662) (lf 4094074925) (lf 4094074925)) (node (lf 123709958062288) (lf 1130533261996294212) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408183) (lf 1153051260938453072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 9298167903037351002136) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012101) (lf 8265006136212335362102) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 1153051256106614792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603750411) (lf 123156577386531) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 963857187447881758) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 9298167931624653324364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986896983) (lf 1153052356557783062) (lf 7986896983) (lf 7986896983))) (node (node (lf 84023517546408279848181766) (lf 1008906378532118582) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 1130534358420930582) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 1153051257985663012) (lf 3227913) (lf 3227913))) (node (node (lf 1212556) (lf 92369178198040) (lf 1212556) (lf 1212556)) (node (lf 4362592287) (lf 7379562416274619760686) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 1153056760107286632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 734173610880778264) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 100063074959414) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8707836058382994440206) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 94563235029036) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864357) (lf 1008900885806055468) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400389) (lf 1130511267736879112) (lf 16443400389) (lf 16443400389)) (node (lf 7852597305) (lf 1107986671322202144) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145159) (lf 918844280247222339) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 7896026213243641315372) (lf 106115288703145) (lf 106115288703145)) (node (lf 137453853360330) (lf 1130517866685792292) (lf 137453853360330) (lf 137453853360330)) (node (lf 3522841) (lf 8707800052675719594040) (lf 3522841) (lf 3522841))) (node (node (lf 35736342749209) (lf 7379481339386699038744) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222010401) (lf 918829989012013102) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 7896026202248525037592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 7527136372163099492404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 936823494652723208) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 83570400452632) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 7527082316872943042590) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082829) (lf 105560633098304) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211053) (lf 9076861015148939018260) (lf 7584211053) (lf 7584211053))) (node (node (lf 29138736029701) (lf 1008901980485607470) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772796951) (lf 900825489865244736) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577667287) (lf 140754333827084) (lf 16577667287) (lf 16577667287)) (node (lf 1139548161054703804) (lf 1062977062656868384) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759285257) (lf 117655261069379) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 918828889500385324) (lf 2056381) (lf 2056381)) (node (lf 53332555800657) (lf 1130522266074546232) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326247) (lf 1153049061109858372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 7896125281440327368728) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 963869282075787316) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 7969930263337716285448) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758472331) (lf 1008895937332641822) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664260750) (lf 864777997390446622) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879339945998) (lf 8265105225299742343240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549875) (lf 9076626829067826954262) (lf 16980549875) (lf 16980549875))) (node (node (lf 1482901) (lf 1008905279020490804) (lf 1482901) (lf 1482901)) (node (lf 135802102669463) (lf 11275206734) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 1130531059751780372) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 7674728330355460833316) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 8264852997332330070040) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 140754334285892) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 1153049062452035672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 810740302507048990) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399305) (lf 900819986267308086) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 1062926485121400844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879698046982) (lf 783720904101576748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 8265105202209998159902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432137) (lf 1135030259721961550) (lf 14027432137) (lf 14027432137)) (node (lf 135805928259766) (lf 972867685371379744) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301511) (lf 1135007172595253302) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 137999715434528) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 1153022670817132582) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283)) (node (lf 3424585) (lf 1153055660864077932) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188963496369373188) (lf 774708756306296856) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1008906379606097974) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 1153051256509267982) (lf 7584210991) (lf 7584210991))) (node (node (lf 9530605704) (lf 1008900880973979692) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593337380) (lf 900815594260594734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 1130533257969762312) (lf 16443449493) (lf 16443449493)) (node (lf 1693418338862694456) (lf 1044942872669356064) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7896026202252887867526) (lf 1008916274136809539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 7379562415175108132908) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 1153040264211398712) (lf 3473695) (lf 3473695))) (node (node (lf 1297071879269629976) (lf 8264925054926368129048) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 141300197744825) (lf 95665028448302) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 666607513789169672) (lf 15638241477) (lf 15638241477)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 7379562404179991855128) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 864790092018352180) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958119) (lf 1071931485487104008) (lf 1958119) (lf 1958119))) (node (node (lf 2885804043) (lf 774706001822973982) (lf 2885804043) (lf 2885804043)) (node (lf 7449468967) (lf 7379517371482252951582) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 9298122889031309770816) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 882787994900365334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 1135002774548742190) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 1135012670488936512) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134423) (lf 1130511268139532302) (lf 14430134423) (lf 14430134423)) (node (lf 210014103650366) (lf 1071986461069115424) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48930482233353) (lf 138549404860528) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466539) (lf 94565516820524) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517664) (lf 1130537659237564472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 8560262142076933308496) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 963853888912998424) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9298122882434240004148) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8707836055084459556872) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472325) (lf 1134993975838007326) (lf 13758472325) (lf 13758472325)) (node (lf 7583686701) (lf 8265042151815214858270) (lf 7583686701) (lf 7583686701)) (node (lf 62127843434573) (lf 1135017065582559304) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549813) (lf 8560262110191096102934) (lf 16980549813) (lf 16980549813))) (node (node (lf 30238650343447) (lf 1135006070465912884) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 123156577517664) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 137998775877654) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 8781587017975575740452) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 783718704340123672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 7084369475098456277038) (lf 1548469) (lf 1548469)) (node (lf 827427) (lf 1130534362313244752) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 1153052360986968152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468516) (lf 92369580572702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013061) (lf 9298059833138968330294) (lf 119311039013061) (lf 119311039013061)) (node (lf 139104127639757) (lf 9076861010750892507148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 819749701120606252) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 9298167906335885885470) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1135030259722092640) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 828753594659684384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 7896017206044386557996) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 138003205521440) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 9076770953051996094502) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 774702704026288152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575607) (lf 900815588220796974) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437)) (node (lf 3440973) (lf 1153056760912593012) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1188989885655097350) (lf 810737553325326360) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3020201997) (lf 6715398556030482104350) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 900825483825446976) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 8707538824106122330132) (lf 7449927759) (lf 7449927759))) (node (node (lf 13959807112) (lf 1135001672419401772) (lf 13959807112) (lf 13959807112)) (node (lf 134702322573461) (lf 1008901985317683246) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154915823764) (lf 140754333794312) (lf 134154915823764) (lf 134154915823764)) (node (lf 2056435) (lf 140750642249760) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 112155421147203) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495894168) (lf 8265006130714777223212) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 8781713129760258621496) (lf 3244321) (lf 3244321))) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9298122879135705120814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1153002877594271752) (lf 15906676901) (lf 15906676901)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 7379517383576880857140) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 8781325793804024987656) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 900803493190197272) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 7895990176750040891422) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 918839882334961728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 882786895388737556) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 1008905283852566580) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856315822162) (lf 1130511268005314572) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1711436585662906428) (lf 1107999865461932064) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48930482233367) (lf 1135019267223158860) (lf 48930482233367) (lf 48930482233367)) (node (lf 516123) (lf 7896107278036934131756) (lf 516123) (lf 516123)) (node (lf 6375989279) (lf 1130533259983028262) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 1153056756886061112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 864774698855563288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15436792008) (lf 900818889037381684) (lf 15436792008) (lf 15436792008)) (node (lf 1908841) (lf 1153022668803866632) (lf 1908841) (lf 1908841))) (node (node (lf 909820592747806859) (lf 864780749256523806) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384971431) (lf 819742001116659742) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027697804) (lf 8265060189303468556360) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986913395) (lf 1071939182068498454) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876933) (lf 900818886352986164) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 109962437984328) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1130534357884059662) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 140753461166112) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84628054252200188107194376) (lf 6641539518842936737816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362575925) (lf 1008900882047959084) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 972885277557686299) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 1153049061915164752) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 963853890657894424) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098593321028) (lf 7527136373262611120182) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040943819) (lf 8781713103371979554824) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 105564391891008) (lf 13758472325) (lf 13758472325)) (node (lf 167133283991596) (lf 8265060166213724373022) (lf 167133283991596) (lf 167133283991596)) (node (lf 62127843418185) (lf 963882477960216652) (lf 62127843418185) (lf 62127843418185)) (node (lf 974935) (lf 1153049058022850582) (lf 974935) (lf 974935))) (node (node (lf 84022336846697872777953286) (lf 963870386754863158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 7379481350381815316524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 1130517865746268182) (lf 119311441666201) (lf 119311441666201)) (node (lf 3383707) (lf 1153040262869221412) (lf 3383707) (lf 3383707))) (node (node (lf 253979) (lf 92369177919512) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 1153051262549065832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 6641602572536254922782) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 9298077847537477845046) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 1107963581577822222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 900814494748966956) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 1130493675550572552) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 972878680487821344) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488007) (lf 105564055928896) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719529) (lf 7379517379178834346028) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 17181925408) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 1153055656166457382) (lf 3277079) (lf 3277079))) (node (node (lf 122058542669974) (lf 6641611576436974796824) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 918829986730311726) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637)) (lf 3457359)))) (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 7379517368183718068248) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755778) (lf 819754095744565300) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927719) (lf 747672307484590088) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342651529) (lf 963853888912908312) (lf 11342651529) (lf 11342651529)) (node (lf 846771849111306380) (lf 6715425577628246376478) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 9298077853035035983936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 1107966880112705556) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 95662746656814) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1008906383364194358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1130534357749841932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664527037) (lf 1071975465952673824) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143619751945) (lf 7516831811) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 918828887218683948) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 140754334040102) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 8707836088069808390212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 900803495874592792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15436791942) (lf 8265060178308352278580) (lf 15436791942) (lf 15436791942)) (node (lf 128108474212521) (lf 8707745983091911983112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270128132100) (lf 918821190502998046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855780147877691534) (lf 864777995108745246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879407095882) (lf 1008916274136858696) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 2007157) (lf 9076545764274534137878) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 963869287243235380) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 112161461239884) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1130494775867523092) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7674674287159932289060) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 7526983234382605828120) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 7379508373079091216430) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 1130534361507938372) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 1153052360450097232) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 1134990677303492632) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490495625) (lf 864791191529979958) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 1153052355618258952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794827) (lf 123156577386563) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 1008893184392675358) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771784) (lf 1135019264605814860) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986667575) (lf 1153055655092715542) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 100063074762787) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 783720900679024684) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 1130537656955863062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 1153055656032239652) (lf 3293449) (lf 3293449))) (node (node (lf 1540244) (lf 1134999475275661336) (lf 1540244) (lf 1540244)) (node (lf 532543) (lf 7527136368864564609070) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 140754334449752) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 9076870070726705397868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 711652308504789016) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211051) (lf 8781623034677966864398) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026924173) (lf 963864889196724268) (lf 14026924173) (lf 14026924173)) (node (lf 64325255864341) (lf 94569275195436) (lf 64325255864341) (lf 64325255864341)) (node (lf 14161584277) (lf 1130517864806744072) (lf 14161584277) (lf 14161584277)) (node (lf 7852466233) (lf 140749836845088) (lf 7852466233) (lf 7852466233))) (node (node (lf 6715326495144419672198) (lf 109962102161480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 8264961094718503436332) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 1130522264732368932) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 8781587028970692018232) (lf 3359007) (lf 3359007))) (node (node (lf 53328528793625) (lf 7527055291976643887128) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362575905) (lf 9298077843139431333934) (lf 4362575905) (lf 4362575905)) (node (lf 6778560549) (lf 140754334679156) (lf 6778560549) (lf 6778560549)) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 8264961083723387158552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 864790089736650804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908967) (lf 972852292208558088) (lf 1908967) (lf 1908967))) (node (node (lf 7379454317793297612932) (lf 1134990677303123992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 8264952079822667284510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 1135012667535769664) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1153051256911921172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 95665028186147) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 963875884648546368) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 1130485979371716622) (lf 14564384919) (lf 14564384919)) (node (lf 210014640652382) (lf 1071984262045827104) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945329673) (lf 1135024762163740739) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 53332555735073) (lf 1130531062167699512) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 9076861041537218084932) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 8265060162915189489688) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 98963563331636) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 8560226073697495678984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758472331) (lf 1008893184392585246) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664227982) (lf 9298023791147809767454) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 963880278936961096) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 1153029266813255702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 98966986162228) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1008923975550238806) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1130533258775068692) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 7969930278730879074340) (lf 3260675) (lf 3260675))) (node (node (lf 119307280490633) (lf 711652311524687896) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 1130522267685158992) (lf 876645) (lf 876645)) (node (lf 3440955) (lf 8781713147352444665944) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 819747501761806366) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638143177) (lf 7896107283534492270646) (lf 15638143177) (lf 15638143177)) (node (lf 110016824881924623630630988) (lf 1107962482066194444) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961593105863866925062) (lf 783720897659125804) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 963857189192777758) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 138546787516494) (lf 15101206733) (lf 15101206733)) (node (lf 135805928128694) (lf 1062939679260966944) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985504407) (lf 1135007169977540662) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 7379508371979579588652) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 137999849668640) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 8707836071577133973542) (lf 3244301) (lf 3244301))) (node (node (lf 18144022421519) (lf 7084324427007554584600) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 864786793483468846) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819)) (node (lf 3490121) (lf 1153056760375722092) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205143286557491204) (lf 774702703288090648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3020251173) (lf 774706004842872862) (lf 3020251173) (lf 3020251173)) (node (lf 5167996939) (lf 9298167919530025418806) (lf 5167996939) (lf 5167996939)) (node (lf 62129856700463) (lf 9076870019049658892302) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114358739894408) (lf 94568939651116) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593337364) (lf 918829992770109486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443285653) (lf 1130534357481406472) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338057388088) (lf 1062957271447273504) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7896026205551489900678) (lf 109958679560259) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 7527136367765052981292) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079))) (node (node (lf 10625756967207516225560) (lf 783709905562746904) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728441) (lf 1135002771931119662) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 6789068426640514777096) (lf 15638241445) (lf 15638241445)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 7527136356769936703512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878649892996) (lf 9298023803242437673012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911015) (lf 1107960283042938888) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 783715955963707422) (lf 9597722763) (lf 9597722763)) (node (lf 7449468943) (lf 7527091324072197799966) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323533) (lf 1008911877164236864) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194665) (lf 936831191234117654) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 1135002771931029550) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 918844286421270600) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716439) (lf 1130517865209397262) (lf 16577716439) (lf 16577716439)) (node (lf 1720439936224313406) (lf 1099008059235991584) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48932092911641) (lf 138546787516483) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056371) (lf 1135001672419491884) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600452128) (lf 1107986671322202139) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 8707836094666878156880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 1008889885857792024) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333810761) (lf 1008905280094470196) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535279146) (lf 8781623031379431981064) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1417357) (lf 94569275613228) (lf 1417357) (lf 1417357)) (node (lf 7583834159) (lf 900806794409476126) (lf 7583834159) (lf 7583834159)) (node (lf 53331750412361) (lf 963882476215320652) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 8707836062781040951318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836387863) (lf 864791188510081078) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1135030262674980960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 1130493676490096662) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 9002947946860493013028) (lf 3416479) (lf 3416479))) (node (node (lf 972861642219094152) (lf 810740302104395800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 1130537660848177232) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 1153056759033544792) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 963862689837924382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 918834384776822838) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 747675606019473422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222795) (lf 864785697394393132) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 1134993975838375966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512451469747699730) (lf 1130480481410842632) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913385) (lf 972868784883023904) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782161559) (lf 105558351306816) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 138004279394336) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 1153040263003439142) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 7895981166252251250712) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 7896107279136445759534) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1108015258624950299) (lf 7852597349) (lf 7852597349)) (lf 3457357))) (node (node (node (lf 1188989885655097348) (lf 810731500307120152) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7315234853) (lf 7084333437505344225310) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 7896107289032050409536) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 1153003977911222292) (lf 7449927727) (lf 7449927727))) (node (node (lf 13959790728) (lf 810743601377476654) (lf 13959790728) (lf 13959790728)) (node (lf 101716973625493) (lf 95668786823214) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154513055892) (lf 1130484879725854732) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056427) (lf 972891874627551264) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 963882476215304259) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845361676440) (lf 864785693971841068) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6376054863) (lf 1130511269750145062) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 9076861034940148318264) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 1008901981559586862) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 675614713043927048) (lf 16443547845) (lf 16443547845)) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 810731503327019032) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 7527091336166825705524) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 9076473698983914684424) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520453) (lf 918817891968114712) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 8264925058224903012382) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 7896125303430559924288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 936830091722489876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 900815593925050414) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 98967321706548) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166656897046) (lf 1130517865075179532) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436585126035516) (lf 140751447654432) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31337759301641) (lf 1135019264605519939) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 778271) (lf 1130534359494672422) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 7969930296323065118788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9298023787849274884120) (lf 1368103) (lf 1368103)) (node (lf 14362935430) (lf 9298059832039456702516) (lf 14362935430) (lf 14362935430)) (node (lf 7584161895) (lf 7674728314962298044424) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9297978755151535980574) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 918844282663174216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 1107967979624333334) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147957909) (lf 918833290969448500) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 1135017068535447624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 140754333843470) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 1108019656671526944) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84122774184073) (lf 6715326495137909162008) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 1130522266879852612) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 8781713142954398154832) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 9298122867041077215256) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399365) (lf 864791189248278582) (lf 14027399365) (lf 14027399365)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758734477) (lf 109962438402120) (lf 13758734477) (lf 13758734477)) (node (lf 167133284139054) (lf 918821192918990878) (lf 167133284139054) (lf 167133284139054)) (node (lf 62128917192781) (lf 9298122895628379537484) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 8781713111068560949270) (lf 974903) (lf 974903))) (node (node (lf 84023517438318590189256710) (lf 963870381587324982) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1130531059885998102) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 8707908128071660404772) (lf 3178761) (lf 3178761))) (node (node (lf 12684796045) (lf 963862689435271192) (lf 12684796045) (lf 12684796045)) (node (lf 4362592311) (lf 819750797209681966) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130534362850115672) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1153052362060709992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 6715389548831227346974) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 963870381587415094) (lf 128107668971721) (lf 128107668971721)) (node (lf 9298226494919463764140) (lf 7674584203072756809742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 918828887084392492) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 918828893258481708) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352197) (lf 1130494775062216712) (lf 14564352197) (lf 14564352197)) (node (lf 7986683961) (lf 1044936275599491104) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532423) (lf 105560633008192) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 7527091331768779194412) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 7969930289725995352120) (lf 3424537) (lf 3424537))) (node (node (lf 122058542669966) (lf 6715398552731947221016) (lf 122058542669966) (lf 122058542669966)) (node (lf 1581121) (lf 7896125293534955274286) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 140753461166107) (lf 7315693605) (lf 7315693605)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 7527091320773662916632) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953832472922519257092) (lf 9297978767246163886132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798631) (lf 828737101985218568) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490135177) (lf 1008895936929988632) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674276) (lf 7084360459103108497438) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 963875879145553984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 7674584206371291693076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 945853788350218387) (lf 963865983540813870) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 100066833334326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 1130537656284774412) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606975676) (lf 1108004263508508704) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31338296188949) (lf 138546787237955) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 7896125292435443646508) (lf 1548467) (lf 1548467)) (node (lf 123160269340830) (lf 1130511270958104632) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260711) (lf 1153040265016705092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 9298059816646293913624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 918833287546896436) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 9076680864566774104072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155211) (lf 86866653634590) (lf 1155211) (lf 1155211)) (node (lf 1071961176664260774) (lf 7896071241543333707806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 109958679609416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 1153012774138593302) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925125) (lf 963869282075697204) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 1135019267558703180) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 1130504671472320532) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 9076626836764408348708) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 711652309242986520) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668560) (lf 1130537660042870852) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506487) (lf 8707908156658962727000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 774711505488019486) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564335817) (lf 9298023804341949300790) (lf 14564335817) (lf 14564335817)) (node (lf 68727060930605) (lf 882782497342226444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789794823) (lf 11275624560) (lf 43432789794823) (lf 43432789794823)) (node (lf 3557187603) (lf 86868935426078) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078755400) (lf 117655261069390) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805189939383) (lf 1153056754604359702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834835) (lf 100066497790006) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 9297942734051098345516) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1130538756467507222) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7969822193439333613606) (lf 3326217) (lf 3326217))) (node (node (lf 1540236) (lf 6420241640352802766872) (lf 1540236) (lf 1540236)) (node (lf 4228309039) (lf 864786791201767470) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 1153052362329145452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 92369916723224) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 774706002561171486) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 963870383332311094) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584211047) (lf 1153040261392826382) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026924169) (lf 963864884029186092) (lf 14026924169) (lf 14026924169)) (node (lf 64324987297813) (lf 810743601713020974) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449541) (lf 1130522262853320712) (lf 16443449541) (lf 16443449541)) (node (lf 7047159865) (lf 936856480001851424) (lf 7047159865) (lf 7047159865))) (node (node (lf 7895918115861830975622) (lf 109956397858883) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 819749697698054188) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 1130531060825522212) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 9076734934150581715000) (lf 3408159) (lf 3408159))) (node (node (lf 53330676293663) (lf 783709903281045528) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543137) (lf 963865983540903982) (lf 4362543137) (lf 4362543137)) (node (lf 15906709733) (lf 140754334695542) (lf 15906709733) (lf 15906709733)) (lf 3342675)))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 819738702581776408) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 7896071253637961613364) (lf 13758963909) (lf 13758963909)) (node (lf 15638257831) (lf 1044909887320227848) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 92369916772382) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 810734801861902366) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 8265105220901695832128) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211049) (lf 747680004065984534) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182836929063844724740) (lf 95668451278894) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 1008911880922333248) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130493675953225742) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 1108013059601661984) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48932092846101) (lf 123152819290179) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 963864884029276204) (lf 1564843) (lf 1564843)) (node (lf 53332287299617) (lf 1130533261190987832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 1153051260133146692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 918817894384107544) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745221) (lf 1135006070466002996) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541313192) (lf 1153035862943596552) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1155205) (lf 86868935335966) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 7527172388865490616350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 1008916275210747976) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980549861) (lf 7969930271034297679894) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044108140563) (lf 98963563241524) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 117659019378774) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 1130534358286712852) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 9297870665461944008728) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 810743597954924590) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1130531063778312272) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 9076861052532334362712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 900812295054622750) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270217) (lf 8265042165009354391606) (lf 14564270217) (lf 14564270217)) (node (lf 110016824881924623630630956) (lf 7674584201973245181964) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593105864873598986) (lf 810742501865848876) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12148170899) (lf 9298122870339612098590) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1008923971792142422) (lf 15101206729) (lf 15101206729)) (node (lf 1112522164304265398) (lf 1107975676205760544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171548823) (lf 900825489529700416) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 7527082324569524437036) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 138001863180320) (lf 778315) (lf 778315)) (node (lf 3293453) (lf 8781623047872106397734) (lf 3293453) (lf 3293453))) (node (node (lf 86440483642843358226989070) (lf 7379472332187444281368) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 1089999768121016482) (lf 140754334580840) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3375437) (lf 9076897093423981297774) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188989884648439812) (lf 783715955561054232) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7315234859) (lf 9297933719155262193694) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 1135007169977909302) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 675621310113693716) (lf 7449960527) (lf 7449960527))) (node (node (lf 114358739894408) (lf 94565516730412) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593222676) (lf 95668786544686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915823812) (lf 1130537656016338952) (lf 134154915823812) (lf 134154915823812)) (node (lf 1693417238545760312) (lf 1071964470836232224) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253401) (lf 1135017065582231619) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 864785691690139692) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338127) (lf 1130538757407031332) (lf 6510338127) (lf 6510338127)) (node (lf 3522847) (lf 8781695115361749106744) (lf 3522847) (lf 3522847))) (node (node (lf 1297089473536073752) (lf 9297942723055982067736) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 106115624304824) (lf 8265105211006091182126) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 7969660047360073564168) (lf 16443613413) (lf 16443613413)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 864774696573861912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909065) (lf 7527172400960118521908) (lf 15503909065) (lf 15503909065)) (node (lf 2023655) (lf 7674584199774221926408) (lf 2023655) (lf 2023655))) (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 819741998834958366) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9298167925027583557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194641) (lf 972859988789952534) (lf 7584194641) (lf 7584194641))) (node (node (lf 12147925139) (lf 819754091852234787) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 109962437705800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038103) (lf 1130522263255973902) (lf 14967038103) (lf 14967038103)) (node (lf 141304224555201) (lf 1108015258624950304) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48932092846089) (lf 756691609017630744) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 12986944728738332016672) (lf 1130538758749208632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 9076770976141740277840) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 83570400542744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 9298167918430513791028) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1153040260990173192) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679501) (lf 95668787241006) (lf 1679501) (lf 1679501)) (node (lf 7583834157) (lf 9298059819944828796958) (lf 7583834157) (lf 7583834157)) (node (lf 62127843434569) (lf 1008918473160114252) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 8781623039076013375510) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 918834384642531382) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 138549740404848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 1130494776001740822) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 9076734923155465437220) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667668) (lf 864783497632940056) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 7527091332868290822190) (lf 1548461) (lf 1548461)) (node (lf 843843) (lf 1130538760359821392) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 8781713156148537688168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1008898686111711262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 7896125297933001785398) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598604) (lf 882783596853854222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 783720904437121068) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1130481580922486792) (lf 1761491) (lf 1761491)) (node (lf 7986913369) (lf 1071947978161569824) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 810742498443296812) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 138004547862560) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 9076861025044543668262) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8265042160611307880494) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1130538762238869612) (lf 7047258181) (lf 7047258181)) (lf 3490125))) (node (node (node (lf 10268778631) (lf 819744752580083736) (lf 10268778631) (lf 10268778631)) (node (lf 7315234829) (lf 7379481342685233922078) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 738671705165398036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 819750800632234030) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 819754099502661684) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915709076) (lf 137998104789004) (lf 134154915709076) (lf 134154915709076)) (node (lf 2072701) (lf 1044949469739221024) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 1008918473160097859) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 9298023798844391161900) (lf 516157) (lf 516157)) (node (lf 778327) (lf 1130517866820010022) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 1153051259327840312) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 7527082313574408159256) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 9298167915131978907694) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 6789077433839769534472) (lf 16443547813) (lf 16443547813)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p35591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c8534243a2c6185c1018243052e0b1c16086510c5e112c2088f32a2c70fbc768515f805a00a48af516180f601dc0bd802d22bf3a3c2788f32a1df07ec0c3831521de01ea8aec2990459456e0168410a2b30a6c11651578cca11ec2075155880617a4209515380de42028a8c4df0a45453e0288e66a29b0604768514b863a450a72bc02b004e395a8a4c8050e9906be0d7805f01290d1630f806308550d0e1a183950689451e02b81d5028d45162f88634a19707e4865514383f644f23aec83f0eb9450628a842aa27f07ec11690ed00f144f6304805b045d44ee0fd810102fa0c5411781490f1e20c43b2513980d210a289bc5890b5541860379060a26b055c2c68522a26704a427d51318a261092897c45d0be618ba741c3a9074a0e9c5b0417582e23a0c0ca8ee482e3064c0cf8e88803305d400c8170a25b0804022821c8cd3151c2d546658cd21714332479790761e5a895c7230b6144a63008224a24f18fc34251258d4e1af2891c6a70bfa1af2890c58b03cd447e1f183e5048544761f0833c8fc71f6442987e2a2371eec41251198d4e40f288bc1330619445604e80228db31be439246d58daa173436c5019a03215aa889c121039944461ee906ea21f0e5c147510d90d21ee61c587c70f71442e191910990c61eb642387ac89cb139409084faa20f13d40e651058b861a12881c3dd0d0944062c585aa84d308141348022a1ff0c5c11750fd87ba0fda87dc01b0bad43e620e801308f143de30d8682a1eb0b541d050f3840618742eb50f183f6060418e807321df08bc876c68b0e8d43ae125861d00c208fa874c61d0d05439e03b877f8efe439642687488f3b20fc3ce50e38c5608b4870c68b10391e664258798a1bf1b746df50cd84ce0ab2355c5d70df61aac2b542f98bee1c2c32f82f9093e433433050dd8c2218c2428c9c90982271239ec8510e7a20242cd484590aa1bcc39fc73f1089436e1d48702a1b3100c20850d799022af40f58a2c842707e410950d5855a1a1a869c3ad0e053fe6308862e85f317dc38586610cbe1c2c39183b30bee030425185690d12410c7fc903504ce1af417c83a0a1a3100c2ef84330821433e3aa8780a19b1c8c1d9868920863fe481a82670d7a0bfc14650cb85d2178401a8214a1931aec38750c788e615b4243500587c64012862c4170945430e0e283d10276076a860c1c507aa03440ee50bf8d6e1acc2eb50bd8d8a1c5285dc3af0ca61c1a247c80f10221f0a244c4890aa6123a85cc509216f1fd43b850b5898219c47d64401840200fc2ff82ff04a2088a1ffc401071a0ffa399c7490e63003c3998730a167191423c50ab80da42aa858c59d215f1c6c856cfe9100d1d9e4238766a157148483650a98bea092431950a784060cbc1268240a14b178410950a38a2610aa7d1c5f10c613e7e30f86a706661b5a7a8c2db07413d3e7a786e31ea13d6e37786e51eb53dbe16a833e9ecf3e7c7b38f690dc63dba7cfcf9f1f361b9c7d14f9f8dde1b947cf50a1820a05ca84fc201009a008a84ec4df0ad5426e225908aa13321343af482f909620ba84bcd250ad54256300804d08391f3e40287cea12721343bf50918d4e1b5a847c515089e109a846c4512117185421450898a2a113c21547878a261b5a39dc73b0f0d421e30d8623055d41d62bd858517311db683a876ca10b19ac15947738e821dca800c8070b391f9680087e4a10718fc34150818c4610a283fc203048541f6085816ca0f704140b6507989a216aa83bc3bf1fb941d642f8806a0e704c40908022a0e3174435e506f84ce0aca836c61f085941ae82f859ca0d3188c21650678406188c1215065876a0ff23aac83f0ea91f8642f87e08ec320c43b0482b907e20aa388c6f90e21418e42687caa0c3188c12047f190be1fc23a0c7410fc91e564298794a0bf3fcc40447f790221fda3fac73f0fe941761da81cea0b71f3c4028784a0b31f2c426881ea0af0f0c0e750558d5e0eb43825053876218e2828c3b507ed413e31f8660a09b1cfc3d68322a0971864341504984ce0aba823c6130c5d41162f886bd0b9a18ba31cc133039918de31b85c30c71410e2e685d10d0541062e185c50d0540fe2c18ffaa07b1864369485d90ba217c41948398e8220e281dc71920733fa442750378b0619c438a503587660fda819c36d1fc940c61a3839b056d40be1028207074140b61ac902b8b060f3433890299fc60fc2813c267052540960ae81bc9fc73f8c38d50238f12212c3e45021878e401a80fd00d07e1407610b83b90519406e1d483a71715406608681e48f4b214c3d25017859a0bd280ac06d0851404e16a901184ce0ee41d0500f82220682806cff30f7d402e1ae835913f940261dd81270399401e1668322a00b05540f247c58be218ba345c84b0f111a2634485cb0d151d0e3a187c4a00719cc3638716902b19c42c186c70e291cbe39788150b81400641d88649fff19cc7fec5870e353fee338871a9ff30f743914ff7820a008a7fac4df09f53fce42988509fe31ef47f7c85f0ed93fb62c281c50ce20f6438d81dd1fd7219c3bac8110ee93fa642f885c8e8b217443287450e82213c3f287070aa612ba7f3c36b1fcb0ec41fb4fe390ba217c3de40c7818e0efc0e74fe1898215dc2ce4fdf87863f7609481cc8b4307142bd83cb03b5167e2d0854f0b3d) (ReplayFast.packedGroup 6 0x453c7a085010a26145479f8ea902f6040403c874d0e8e1f2c402884b118e1e443b1914b02923cac18890609e83387c79a91a108223a3c19d8f2d00521b5c7a0514f80aa470c1018f2a8f971d243e5874e9e833cd48d08e1f22f221bc4e091c300f2453c3a4874f1e7e1f2e42687bb0f9620947a0514fa29e01e28bccf352342387c00181b11d52014c03d874d100a1e448a78f3f22963cac07d8623237d453e30f91b91e56080c198906086773cd400191c1032645e4754807b238a3cfc30f833b237e453a8e2c6e500050cee30f91b91e56080c19d9060a2f3000c8bc81930052014c03c861f23723cac037842c88233cd48d08e1f238a3cb420885151d5245340db853d1381104679a91c51e5a06dc70f800308224534754806d020a05cc1998f3f22b713cc36e8f3c9e83000c2248f411e6611ec20185df22b546e600186090e9a20143c891bf2371104679a91c51e5a06dc8d08e1f10de10448e1c05500a63cac7548871865e4182208ce1f1e6a471479681b7000646844e084491e6600b42ef8871235a01e43a4884d0f96104423d8f412385471e304915ca38b3cd400191c100061b948e1cf3f0c3e46fc07d51c18a2645e28dfc069085946f62ef860523771a5c31551b9a2ba399a8dbc02d00ed46d600186eb09de3cf23cfc6210f3d45e63728f3e9e73000c34e869722f23ce28d9c6210da14686001862504ba468475491b180d6188c8d7c5150859468670f914d234146b60168823100a1d3403b51a19c3e014c001862504ba4684217806f0c46112479984030bbe00b403c87490e9e21343dd87cb104a104423d8f411e7e144c2164f418006112479985df085e181c31586dd0d3a1a5c7a08f3d1e723cec2fb863f0e16197a88dc74f223618aa8d0c0030c4a466e8a9825ca327446c3a7519190961d1c03d4f378d3a18aa28ed0e500f1000e79b8615000610bc28e919d1c3d40560d991928a3b3cdc30a8003085e147480a515fa1da01ca28ed15f23423cdc001831d1e7e466c79a84392321125628e8494a3571e4c2e087bb103546a630a91a7885e10a28afc0031e6e469c2f98f3308723cd48af8ea9214701b4851515f9e6e469c2f98f33005a468402a81fb22be01a4733829904521e244258747229a01ca274c4e90ad5457e0018f37234e17cc79984391e6a468402a81fb06723cfc307915f045d405680a8ea8a34f000c2178f37234b1854317515fa29a457c3c4884b0e8e468402a8072a34701b4290842aa3373cdc30a919b0005468679b8615000610bc8cc8f2aa277016c89d519f8c2a46760318428a33710bc898519980de10a2414c84d10511d664258758a32f09fc2f284830cb11e663cc82c4a2f707ec8bd5195836a464e01e80948f63217c3d8838aa2c3138408740039e6e000c0348e6700c6387c0368ea900de3cac02791611e6a062403d87490e9a213440287cb0f2245742d9824323231c34799516188aa18548b0874d100a1e448ae860f22623cfa386c6150e19463e0fd829900f643b4114515d83f645728c6c5ef00f9462e1ef81e0a31307541f781f2a30f1a9c36940038006387c79b91858c2a11642145183840641828c0c1791da11d7e2c683df03cd0456426875f022945fe1da81c8a2fb0e6c156517b845a0b1c3ccc7990f1145d61ed833d071e0fda8b2c617049e11948b2516f806e040420981490f9245ae42587628b7716ec2d99157862a08ba6b5c0471ad545061998018a1ff07ec87f46598c761962853c0431fed428e30a8455228135ae24f841c8e1b17cc8b644958a3215aa19cc61308aa428a001cf37000616ec2d99175214e3cd424a83391e7e45d48538f350c2a45bc3738f2c867316cc8ba90a71e6a16ec19c84959e56015424a43398c2a080c8b590a71e6a067c03d8749109a1f2c10185d922ea18546b5862f08963ccc01685e91e7a1a9c2eb86430e1a1b4c19bc33706720e82386c5d90b721c3435e83b922ad45e68418f3aa2ef13cc74751759e72179484d8f32a2e7080c12051718c2a112c8b2c5f30c691b5e0c68ed080073cdc00190a71e6a185436b8f3f22ca3cb48b78f2b03f601543078495892a1d344028791045a0a5c30a829b224e3cea8b7c5ef1cad43fe30790fea2cb429c79a86d70dce3cfa03ec63f0cc501ee03d800100f91b5e8538f350c2a1b5c7958055092a1d2442687cb048645928b6c44b0c5d1b5e30a82030dae45ae796824d0f3f0cc412046d7a14e3cd40cf879f0002014c03e8ea90e92148419d884d0f961b5a3cfd0a71e6a12543a4884d0f9618542f7879f0c5d42860d490a0a2d318443434e57849a18c2001cf37214e3cd40018f2b00aa12543a4884d0f96422c3cfc44b1e66090e2018242892b18546b5807b00ee0624012802d1cae3aa4799844b0be6107421584df092a147c2b54243805a104a001d0a71e6a185410180031e5a093412083311e7e093430a86df1f463cf2001cf390406000c83090a71e6a067c30a8429089618b4799802d00fa1d243a6884d100a1e7c3e584030485459e13783a08daf185421586d708961a9c799800d1e794596799844b0851439687287ca801b00b48aa40038622429c79a819f0dce3cfc19d8ea900a601ec3a48747109a212c3e587630c2a10b428081490006003430a84290826112c799516383f6183c18e822ea14f185422a84288583)) (q (ReplayFast.packedGroup 6 0x41fa7a7c2ab1e9d438e871908e828b04040be8144a3c70d9c1fb4285850a190c04f40d98b361ecc40440d784de175a002c0d9000a035a8f0c29d0d0109c62e5865e813f027c13851d980ae47628efc3df07f9477629b85291489476e30891d4a3b3075406c50d188fa43428ebc44d227d47562f78630a3a70e440e751d18c3610b28e7c31d0a062c2a8e6c5df0d4218ac40e91cb8d1642c28e4c18b0632140c50941238246043a847c033211d416682c840ca38f28ac8ad89aaa38b267c8ad89c8a38715842d751c1876a07328dcc03722a946d61c681cca347080c30e917300460b6408751a1871a3f728cbccad22b62ae28c8c4a3230315842d551778fd61f328b7c41d0bfa13ea8adc58b03c544fe0318426a27b018c426512988ee0292818c3e12061447e1cd8346a1e311fc86c50e3a0b24292864d0a50bbe00dc863c81f2183418c36b50bd87220732858c059238d42a6304822ca14b177c315508f88fe43427a3c6a10d3e3d1a844c3dd20a1419e2cb8b22a04302bc0114f39a0863ce27cfc61121053d6e1dd81ce9e9f187411f485f806e1b5a007c761001d214e311842a909b1854215484b81961cc2423c17f22dd20fe02990f09077015489f48318c12438a413c5db1e6d0be631f82f890373d6c7a7481980a2471a40bc693232d204602a915c8b77016c2dd480f83f242920b8c19902e1201637c90c8900715fc85e48018972431a0ebc1c503ad07760e281dc842307e4108421583f20852206c4030819103e201840e882b100c20a47ff869640820efc1c503bd076e0e281da83b307140ec423183f608c2114c1fb045108b60fd822c845707ec11547c7886e46423bbc7c70eed1dae3e3876a8f6b20443da47df9022203a3eac8110fbd1eee40887d48ed320443b447398f761ce23a7c7bb0e9d1cde40287368eaf20143ab47dd90761f723e9c8470fa51e9e42387a68c7b214c31e47b390a61eca39ac8530e691f6642987d88fdb217c3f647a990be1ea23d0c8310f411fae41f87ea8ef720fc3bd42d3909a0b4a3a9c84d0ea51cb6425872c8c7b209c31e45c1903617023fec8190b811fee40b85c08abb200c2ae47ef8ffe15723f6c7fb0ab91ed6400855c8f671ff42ae44dd8fde13723d0c7ed09b90e2e3da838a8e6b1ecc1c542d38f420b4a007c735001d1cb6396800e8e6f1cdc00747398e72003a79fc61b08493cf629d91369e77080c88f4f35840244a2799c58521813cb61ee90349e5701b48474ea980da4222412c617215109c61028270847f080c11f423d840608f22d0c1ef0b410896100822484470804111421f8402087a110c20104411c3e37c870e85bb081c16e421d84020872389c6f90e251f2e30f91a2858301ac160479f80de419a3c9c49b08391e3e1cd8397067d0a560a6802280070ccc14a805f00063cd422b8515084d1d96125887080070a5400186ef0dc61ba47968f3f1e7a14847cf429586661d9403086230852000c3c78f2d0666115c858429185220e4414a478f86661e3c79a876500c2188c22b84288f1f0ccc3b2879f0f951e2622684288ecb3aa4795805b000618240fd83330f1e10bc2268f330bbe1d94871913d1e761e4c30d87bb10491d967548f2b0eca3cd4188831d1e7e187c3c447b78aba0e2c3db8800a29b10dc2094e8f8c3e10a23c7c7651e6a0ccc03184290006187c8a647658666000c1a28f3f0eca1b7479e918122ed1d96199805b068a3cfc18e800322861e3c418876523420524080915b1d1d4686199845700c614042135191806e104a8bcc45722b3018c875c61b08510d1622b8513068935ae2fc8d6aa0270f8480947b790221eda120c24b00c2080c875861d054a0aa4120479f80c2092c3cf515783aa267a8a7c7bb0f250906120913186520e8279cc6190da120964128f38a1c707ec14d869721c54386870862aa233010423181aea1631bbc79a50698af242c2830c203223e078279ccf390c550dee198837a9e83080c198862104791e7e101879e9c3f187c898476385be045a209c4030bbe104a3a6c06d20d11b5e2018412845f07ec117433b83f618248ab43339c3e0cec19987630dae1d3475480030a4245323a6c00320c23cac8a78443031201ec001860903f61d344028791228608b48a5831105363cfc79d86e922323cf236bc7630676000c31286d704b91f2e8a680028daf000c8a686d70c461e2600186e9230e3cf236bd15900050cce0018e1f0676110c3b18f41229e1f2c754806d10e23cac36b878910961d1c4638e8f21420ccc8a64871840621c23e5d14f0006110c0c490611e561b5c8c887888daf000c30487cb0dae10b2830c003040641848acc331229b1b8c79f4f418006189412e8ed180de41a2463c029032a01e23b1c00306761bbc79646d78c46186c7958f3b082307ec8ac433b9e6a468470f8003067610ec79984110dae140428985151e7e3aa48a6914f09e23a3c01481011da2000c30390f100e63cac3a3820320c2212c188876302911b5e70f8003067610ec7998f3509e23a3c36b8e1f1e6a0cec217800308763ccc20884f11d1e00a48d0914f1da2231c7548e6780da109a463c0730e9a20143c887cb0856180c30f86231e7e43c479547cb800601bc0348f2b238e399a208ce1f00060cec21d8f331e6a46d4796433b9e6a468470f800308223a3c014833b1e5a) (q (ReplayFast.packedGroup 6 0x1d2c3f5879d085e11447d48699099a0b1c2c883e71fab1ca47ea524ba4963f32926c18b1c923f3414e8051004e02648f587470eb20354925c4ab249611447d451eb83163924039819f030e47aa925c18b1c9201447e692491d92422c0c3806f00e63d7c3a3860d0d162042924c06d2115491e2f690d8a43b185490e52458bd60852878c5ed21e1490e16a8340a48310bc31b523f9ebe1834116523d9f6e48ee0cd8f1ea473066478f52378be6118431a523583163924012802b04423d22919c077246343b4116522588ce18da90ec4512271480e30a84550c6947c60c58e4902f606548f5cec921463eda8f3d08d1f5211fc8f351d98316392416090a31efa067c7db517980de422a88cc7571d9142060c58e49030e05ec7be82fd1d252b8e225841c8ebb188c11f475783023c7a0c5c7570316018c22b80f101d63ea47388ae303161d5c031803b21023df40dc8457012a095c7e1824b1ebe03ac73890b10f1a1d7414c8f1f23b248723abc75701221d5c8408f7d04963d7c88c8ec900b6095c7e1860904a23d2472d803104f6203c3be868b22ba39c402e822d0536480a3abc06322f23ea40c590811efa06e423480ef1ce244647648e5b202a0254749803f0eae3d228bcc18b21023df40dc806322f2115c04a51799cb6010401f8f951e920a4413d91eaa233062c22b8e5b031645e488c8f95006606bc01f8f49052209ec2f6922d0f021d5491291eb896a11fc2548ae6a2f342047be818b04a2095c1258f491f863d7c2f0827b0c1248b43be878121261a2c3ce881f216239c40778fa90d4218ac162842f05363f3428a8f3ea10347fc8f58f5f00c23f0c0c591791f5211a484051eb9f863f540c591791f5216a423486eb1fa213bc7ca91f101e203bc72d8e711e3e00cc85883ef0f164864831862921b211ec26c517983161bac7e884ef1f2a45e421986a121c6396c01d90a510421e749188f490bfe47ac7af824704423c7c13983ef059147ae0c586eb1fa213bc7ca917908661a848718e5b239a47aa918d17903161bac7e884ef1f2a10cc35090a5103e424c86584f31d2545e60c591ff1f8618148bc8fcca45f476478f522d806209ec1095229806e0ba410a522380b60c54117521d9d92486e28a913ea3e3062c2ef91ef8bba3e542778fd0a3d703ac73850678bfe088a3c1c2d507c20d020c5cddf1f6e062c7a4803f00c647bc8ff8fc30f063d7c8c190670c4608fc80991eaa0cf47fc7e191ef03163d2401f8fb720ce088a3c1d21d08a611348ff8fc324361e0c8f852218b8610a290ec06323fe3f0c8f991ef164a486e031842f243a018c8f7818b1e9200fc21780951f6e10dc21e8f951f5218040788223044204b41dc913f0526137c1cd8269242f054408751ef83163d2412a8fc31f6e09448f741ad80be06b404a521587ba3f9a8f5c22120cf17fc8f54a4f85fa07220c5cfb70412062c52780ef01d6396c148827b20cd465e849881f0c55419e02e844d21d6422c7d48fcd0d323f0c21e8b88949f062c7388a4f1d92017c8cb8fa901e2117c72d8f1f006209ec90a8fc323e6203c3be87810d161e7485882c91ebe0fbc833521588be422a8cbca4f1d9239c40c58fb7232e483e2cb8f1ea38b188c3c4519780be1134571844d00be48747db843d0d4213343f3868b2162486a833c7651ef9293e0c5844d149e467c7e14a4f831639c45278fa91f6e3c7c2cb844d03aa04d421e8063232e2b8e2559202949f04d4738818b04123edc078845f1cb60a4478f827b030a07543ab8e9320ce02340d98f7d07de293c8c58ae2a0cf26844eb81e322b616344ef852713b91d5e04c827b0062015c0fc810101521d443ab872d0f0a16e4109418b9f2a3edc8e2807f242a3c7c7ca8fb703164714046808f0072485c13d8e5b01e23ea48fe9066831747140d9818aa3fb13e48e3c55f0b5547169108ec91f6e471c7d4920f2389471e9108ec91f2a08247db80f11cb60a4478f827b030a26e404880812446275a0c5cf95007217b40c58fa901de03c47388e5b013209ec10987810eaa02a20c5d2211d923edc7be818b238a023c046863723f947167ca8fb708624884764922701d639c478f81d50b2e471404891c6a44f12d47ca82091cb60a44254827b08fe2762910cf951f6e48849138e5b01d603c47388f1f1f5210c42cb92291efa48ac3bc81f6a45700e42f690c0a45306b47ca8fb71f5210c402f92290eca3d7a914d1cd1f86116412b809483ef0fbc0ce81f6a44f017c01c85ed04f6084c3c087850eaa1f3c91190d908fe48967d480ef015202647385223a42a3eda910c2091f6e00f401d8087010a3a4c72d829104f626e40c88f1ea43f10dc90b521da1163f0a90dcf5f0eca47ba90cc059053218248bd51f38d2e480a3c1c42f089a11642298f951f8647cc7d447618f061d8408b52178bda084c82d86d6a42b10c421b8fa9211a3f0a909c6170bea48468b9823f0446404c110520f830a3c7a906c6010445482e2c69150a4130ecc1fb83970525481e3008220a40b00fc10e5203a1d63f32900c4f11f2947fe0319184a3fb1bbc7e151fb86920d0c18a8b0aa3f31bac7e851f7877607328fac6ef1f6d47ce30480eb1cb61a8487151f19f523e548e68e70a3df1bbc7be51ed80721b5a8e6c609239947ae3748fd0a3d31eac19151e7806e103a8f2c2ab0c3a) (ReplayFast.packedGroup 6 0x48f62f0922ca333062c7248f95087600b42ef90f180ee43068608748a0670f6c8194fcd814242ca287c42d0a2a47d224dc42f233100167e680051f86126c72d850f21e23d248f7c5e10c0a1a5c8cb922ca1f3014403b50f19f9a00147e1869721f23edc8789149104647ba87cd0f10e8e1a2c7e6818b1c9243e47af922f80aa104287cd22f21e24524411850f1f9a00147e18605214a18ac7ca85d90bba1bbc0268fd11efa0bfc122822290e3091443850f1a1f23b24287849b1cb63f340028fc30c0a062c72490f1009e01547af807b248a3ea434a90e31f2a48f4925c5150892214a922c62303163924754923ca1e3143c0c58e49093643c28ddc02700ed43e6287818b1c92126c72d802700a646ec8a488230e8e1a2c87c8f4903163924029850f1f9a00147e18605248a3edc917862b214a17642ee86ef1f2a3f447be804d05fe088c12284111ebd49168a48823000a3f0c7e6869723df143c7e680051f86181431590a523dd46ee3ab8078a363446c03b50f9800a3f0c2f0818b1c92014c287849b1cb61d8601380770e92424c916450f8ec2143c7644761800a3f0c0c58e4908823ea42218f2b1f6d143e24d8e5b0316392401380530a1e16d63ab80728a1f062c72480051f8610ec7ca84431f6e11047d4842f1bbe1d1c345850f0b6a133424884290b86172c87c450f800a3f0c7e6806f00d2143a2dac42f084d143e7af92451ce11336288850f0ad5126e0028fc303163924266842f0882110c21d8fa91f6e3e5424d87eb212a17642e185fd1e9213c47548fd100563a4c76482ef02f604043b08214899b3f340028fc30c0a062c72485b51e92178426686970c56208c8a4807a899b00147e185b51e9217847e68605236213348a48823237546c60c58e4900a601547648f5f1e3e066c8d88fb6899b13348f0c18b00ee39222dac4cd031639249258e7100a201dc9258e711f9a00147e186050e8e452441788230d2e42943158f950b6a17648f087eb09563ea2925c045040201a404e802324963a4c7e680051f8618140c58e4901da3ea478f8695031a01ec8a48823214a3e54926805300aa3b247af862308524944216524d9f9a00147e186950c0a062c7248e931e3e063403d9149104642947ca87470d1610447af8623085210b492692518892058c7db91830dde493e1228f7ca49b3a4c0c58e491e3e0634214842d0892138c7db81bd0a46165c2c48a48a497011410084cd1f9a00147e18605031639249258e71013a01a401181051d92014c03b9149104603b47d48695241f4294315920f1f29492e02284cd031639240288fcd000a3f0c3028697053a01dc3a591490f3a208c16290a50c5609cc7ca85dd1e6a0c1c7e85245854242a291fc19f00f5483e2ee8f3b89ea3f42410cfb7089210a2266cfcd000a3f0c0c58e49005a3e540158f490c021fac7d4869500523a4c30284f51fa21774266862b0956208c7389149013a01a403d8f1f213e060479d47eb888e0c4a266c0051f86062c724802b1e9200b47ca80291d2613d47e885dd1f9a181434a862b10421fac26584cd08f64254224920f1f6d48be0028fc30d2e3f32909c3bf0399479e3748fb68f271e4c7e851a98be6117418950f180ee009c72d50a7809a19ba3c9c4f51d250c4e0238792800b00140c58e491bbe01a490e8fa90626000402980551d923d7c85191d91f6e10fc03d874922f2418c7ca90a71e9219bc02280491cb6479c74950a7a43a3ea40c58e4921463edc21f820300d243c49098e5b1d2602748534313800a01a48d48fcd031639241898e93005247c403987470d1610447af874920c600140348ddf22f23e548f38e5b24263d24022866ea427062c7248029240317b436b517980d2426a189c005243a3ea4034818b1c923774189802d2233426c7ca4ddd8316392421f843524023eda189cfcd000a48747d480690316392403b87490e8e1d2c831868b0f3a10447af82031bba396c04e80430626008c79dc1051d9137766ee804900963d248788f949bbb377c845844b1f2a43c47a4866f8492484a189c1351f9a10447af8203000a01a430a809d00860c4c83f823f00460b6412683411e7603a2208c60d08210c4e7e68005243a3ea434c8ddf052e0b1c1f38f1f07de3df418982a7247d0c4e0e38043013a01a48178023020e046408f83a10546026e1a38376800b3f340c58e491ce20a740028f7d06261a2c3ac809b1ebe0b04764922f09563ea4037908c862700147be85b70316392402887470ea201dc03983131cb6026433791f11d2519be1898e5b085e062c72488110cde3e52408c5b70be6012c1f4841d1e9211ec13d80ac862710bc0c58e4923e23a4c02188111f2a13c47db843f0be60c4a408c18b1c9219be21c8fb7214644622dbc18b1c92009401580291e923a4c1f4c2530bea0b8617e8222800b062c7248fcd249a396c0028025005600b40148f491f2a3a4c2fa84f11f6e067c170874700f610bc21f83138f263ea2170c18b1c921a2c04d8f5f05a701bc84d409b8c1a2042005c2eb248900167e68ddd053a062c724924d00a247ac3a487470e961e749258759000a0354005800901360b4c927868b0cde45748bc8f5e85a7424c16282c7074e0fbc1f485870e32218443387950e6a1dd414082e103b6085418985b705a5493e0c58e4900a247ac7e6829d2496)))) (q (q (ReplayFast.packedGroup 6 0x39247388051004a463c7af41ab831639247be8f1f033200247388051004a3d7c188918e82973df4004818b1c9239c402881451f2a00b403b874722d61a2c0128f5f03563b2418a90ef0676180c7e18f1f02ee07540e0814b08aa140421241ab89da3df4004818b1c9239c402881451f2a00b403b874b0ef604540d58f1f1f6e07dc2dac5911fa913b6002905107ba1a22175c115020a01b40b64009800a062c72481451f2a10ec7e18611085e109428084391f6e428c76480251ebe39c402882eb0e8e1d648b58f1f030207548a380090532034a175c1451f2a062c72484391f6e10ec7e190a31d9200b473880510b69051608a814509e23eda0a2c1451cb604542768fc323523ea46ee82ea89db062c724844305d70bac0c58e49247601ea175c0251ebe062c7248e710e8e1a2c17588191f850bae00285f305d5051608a81451f8613d47e891e709e204520a2c11509e20014308844b09da05142b0908b084a01b42914145822a17cc025844b15c613c47db80051ce2062c7248099004e029c02884a5211601b4764868903120a5c03987490e8e1d4c34588110b6e3df208ac0251ebe062c7248e7100a23a4c01481151efa064c0398749028a418c76487570b6618247e1806d21463edc88c8825805210e436b47579ce2062c7248051004a3d7c7498029022a3df40c98756828b1d1c8b5868b0e9207ec9118315020216fc114884b02891d5e03987470d1645722dbc0251ebe062c7248e7100a208a418a8ec908a2492208ace93022a3f0c0128f5f031639240148e7100a200148588791229201cc03b817b032a11047648fb71f52186c7544115a3e2062c72480291ce2014403980251ebe062c72481151e92001430880291ce201443a4874720c61a2c8ae83030b663f442f890a70316392401480050dae3e54175c44b1ff104568f88e71004a3d7c0c58e4904a617d4014805100e61d243a390630d1645742d985bf022a0404764806d211610bc22591f4822b42640c58e49005200947af81fb1ce2014439880991cb601143b18222804b062c7248e7100a200140128fc305d63df42db82c1049a47cc7648fd1022a3a4c0bd830321963d22181c5eb05de01cc3bf8214822b00947e182eb1efa0aa408a8f48855301241f44115804a3f0c1758f7d049a16dc0c58e491ce2014408a87852292490403b4115800a00947e182eb1efa47cc7e885eb05823b242db818b1c92084c3ab80251f860bac7be824d022a00144e582bb13760aa40128fc305d63df41608ec9049a04547388f1f03c2455a175c18b1c9248e40128fc3031639241758f49005639c402891eb0e92424c0058fd10be2418c002861d06060ba4749862f085e13d47ca849b8bda47b2175c0251f86126c0024115804a3f0c73880050c3a05dc1758f9520c23df408a8f490896209208ac115060541862f9916d00090bae0bb80251f86062c7248e7100a2001401682eb1fa217a48308f7d23123d24039874920c6424c10a82ef1d2606dc7db843922a9462612690cb8bea4372830c18b1c9200b400291eb0e92424c005906085d7062c724802d1ce201440bb80050c3a00947e190cb00ea0bac8f98f7d0e961dec76491891e3d47ce2f8916d849a4372865c5f1214f10bc31747938d520b72181c18b1c9200ac02880730e92424c0058fd10be20c0c10a42eb804a3f0c0bb8e71000a1874175879320c33d2424dc5f509351e4e0c58e4900a200ac0398749212608542ec83038bda45b47ca42eb831639240128fc305823df40bb8e7100a200141758f95005a01cc3a4906306063a4c17682e91fa23d242f8849b84924372181c18b1c9200b400281ab1f6e10e436b85d90bda43741248f4885d700947e182c11efa01ac6ef90a71e92045617582e90f2500960c58e49022a126c181817700f61d24831806f004a41842098025000a187424d818b1c9205dc03d87492126377c19a8f490bc2085491e8e5b0fd617f47e886eb05de1ba47be8e93036e3eda830c18b01f50cd6300804d24210096002861d031639246ef8025005600b47a48f950c0248d419a82228827104c7ca4335847e404c8b94303822a062c72480050c3a377c1818e9320c23d248f9806b1e7608fc8b98f7d05520a9419a81930742062c78f80f307de011414389bf07620872830c49b03163924738805106063a4c01480770e92424c08a80050c3a17848658215101e3df416f8f3b1d9205ec4e582bb13760de411c90609e7701ac19791728607126c08a818b1c9239c4002861d00a2377c8f9806b047e45cc15482a5065e0cd41d08f7d06063d2401585e100ee1d24831909323da002c79d8f948607012418183bf043947d636b8f948937001430e849aa3e701bc83050f1809217fc1838222a0c33b2408a818b1c92001430e8e711e3e41840c09156822b04547ca85df000a187403791a7031639240168e7100a243c28ccca3f0972292208ac0050c3a01bc0c58e491ce2014408a4821a3e61a842238fa889d73df48fa84ef23f104564109199248a396c02380050c3a01bc8d38203031639246ef924d0e921bbc3748f7d1fa209147a4802b09d613d47498195022a03fc08080231d9202842b5924f8a3e10b2926c18b1c9201dc03d802b033e493c7a45245800a187403791a72332062c724802700ee1d24849923d1e9209147be86ef1041) (ReplayFast.packedGroup 6 0x167a830c3d90e32414e7f581dc8fcb1f94256503b8b0611cc7db4ff78cfe1c6a7f2c6c520753f564308fd19fe641527e1c279076620427dbc71b0fca12ba13cd05304f13ea681c87049f2b1bcc7bec73f10c53d7e3ea88669e9f1ed4433427984f21c7c6ef8279076e1c7c38787110bee135433185cb1753135c2124851a21a1c721fac3dd07f909e61fa84d5175221446318cc1185e33342c182789d2704448e0427987a60eac166834f0d5e3d0c43087a51fe60bcc38287030aaa09e439a485187ea3a4c4288c7718820b342c183d3076a073c0768f4310c60d3c36387ad064604d48ad8fdd15ba04ec5264f498d9a1c62428cba91d26194c2b88473096a0ed442881ce9e870f4c78fc6c70e313b262af84f69d270fd46358ba919aa30d416683b5039a3f740888a3f069a15c41d590bb10aa1abc3d382f49bbf16246ef4e7181c6448272dc5490b5939261b883fe9bbf14ec2d64ba987ea13545c98b6f17362ea45af85710b060f4c363903b20a9377630b823c87eb0f6c1fa85a920c92cfe01f809487eb0f6c1fa905095c7023407949bb8fee219a2dcc61f23390fd626b84d510421c7c25a836706ca0fd42dc8811139614e46538caf171232ec0e785710ca611cc428c0a7103242ea425c7d510b116e641083f5102216e2423c8550e7e1bda2dcc4d709aa16e441083f506ca1c7c3a984b50cca073c05380f1225a211c5768b2d167e15c432990bb1c76215c3ee8b2508761222423cfaf1e8609f4576482187b6419240cc8570fba122a408c0bd039d1d5e135865e8ea70f6c1af8fe48b730f6c26b84ed20a116d609a86bf0681143e11982ac89db0d9431b44eb8bea087a209c0d115f90cee2f6922c8317116489e414780a201ca004c19324521dfc03d4005800a00240a381f4829701947fb4147812e112c7ca818b1c9200b404b814b085e051c0028611001201a422a845123c210b47db8fa90e921d1c28090630d1645ac2098f4904a63df419d84eb1d9213b472d840f88fe103a276c097029609247af82010316392401681470012011404e802302c203a436b82970b6608b2275c0970296094c7be82491ebe08040c58e49005a100c0a380090b760c5442390d902923a4c23f80ff0092445472d441383163924016842f2401051e00280970c22052c004818b1c92013c02980551d923d7c8ec82ab04921e7c0fa845108963d2421684ed1f52057404e9226812f00140c58e491f8613ac7a48097009e014c02a8ec91ebe21c430e850f1ef9025e7e187531d26001430d800900d2469c0c58e49005247843a4906303ea025c2248412812f3f0c3a98e930b6a3ea435084eb1e92001430d800900d2469c0c58e49005247848a488230e961e743a3916b0d161d24216850103ea052c7db846f032a1ba4377804d1fa23df412282ff1ebe3cd40fd8609215208bc139862b052e0c4416485b907ce0ddc3ab8ec90202051c39881d3012e03a23abc151213e027407e45b5800a186c0048069234e07d40c58e49088e113c2da4753801201a4002861b085a07d47e187531efa1bbc29e8fb68ea713ac7a48fc3029609147af8757103a1a2c3a947579f86052c2758f49048a3d7c30480050c36002403491a7031639243ab9149102220848db8f9490233f0c002861b001201a48d3920e8eaf3f0c0a584eb1e9209147af87910ea742a414b868900090b7608382dc8b6f019c8f245b59f2a07dc7db451d8056439c91e44eb8412052c00480050316186c034842d09d6396c04e826104ba479415584ed065a03a42c681e489db4794155816901d113ae7e180050c36002403491a7031639240158209029648f4130825d0f0a47948a4832f00ee014c764433b801201a4002861b085a062c724819f030e3edc28a8ec882970cec0c58e49000a00240128f5f00aa052c7a4802b00ee1d2484981f509d6396c916923d0bda3f0c2258f9489d70cec0c58e49000a00240128f5f00aa052c7a4802b00ee4524411874920c607d40768fa909d63f0c22592011f2913ae30485e107d31a84315433b8012001421781f580d243aa0a5c005029607d421790ea83eb052c0c58e49000a00240128f5f00aa186c875842d03ea3a4c8788fd107d23f0c2ee84eb0892113c28a85451f2a3ea4764802d09da1f243e8868b0e9e450c19d807906223df4840837889db062c724802d000a377c84790d91cb611ec7e684cc89d707d474990f11fa2062c7248005001200947af8055029643ac1f491e71f850fa6024818b1c92112c22a83e91f2a3edc7be802d033e0bae28e915483eb052c002861b085a43ac0fa8f9505d63f0c2fa863085d7062c7248029000a00240128f5f00aa18242ef81f71f6e113c28a85450a823ea4764817b00f2214488d41f78052231c872914c83eb052c00290eb009a1804225844904463f0c7db86e91fa20bfc27541ab808a03f20a5c0690011051601690c100f10456300845b062500960338f4e801300240c58e491ce201440a28f95005a01dc3a3868b004a3d7c8ae814b0012062c7248e7100a205147ca802d00ee1d248318115004a3d7c3048fc30552126c7a4414b9efa00240c58e491ce201440128f5f1e3e06640a58ec9062a463a0a5c14b031639247be8f1f033206ac17581f703a613b40048e7100a205147ca802d00ee1d2c3bd85b506a607d20fbc0090316)) (q (ReplayFast.packedGroup 6 0x2e043268b8b04831c7c3884183876a193c3288a910e3e32a204bc3b5102226ac13c82f103da28340e6905d0b0e0f6493491090e3e199412085250b52060c1ee83f70c8a0b9c38d88630e7e0ccc3128b1d06ca3af4363809709db144c36a433386923b1c37a42e78d3219c41a486650b0e0f6434b8fa10c6e13b4154836b04ae3af41998a2f0de20b9c61046458692213c42a8fe90e7e1c6c38c86c70d321a5c37b8fa10c6e13b41b58c5b0d5e30120c1c241102226ac13c82f103da28341da905d039a49a4884871f0b0e0f640c18673168a2f8c5ec83af0ae21c1c4278fe90e321b1429d8bdc830720444d5827905e207b450683b520ba07349349109048216942d4871f0cca161c1ec871b10c23fcc0c186451c8a39ac7b546459eaa1a1437e864509d13d563328619000a3b1e3638ebd06ca2c72735c3f70d423dd43088ff90b8a440a722c35507ee0f6c75e4b1d964e2c747358ae4830709e440889ab05e207b41ec85870e36218c39f88611fe60ed4506905d039a49a488482410b52149438f86651f4e3d547bd819903063914763805f20f60f6c1fb4f558cca0d243508fbf0dea13b43638ebd98b62d946288e6b875e25b62b88706848349a4408827913560bc40f68a0d076a41740e691090e3e199405780431cd606740c2819b0a62090488c86891ef63b1c722805f012a0d9483d42418e3e0ed40e6905d0b0e0f641ee83f712da1c6c433877503be032475e904320823fe412082ad04de1a0c30c80050dbe1b8c7e083010d79090680b8d490482380a75ecec7202e0ad24b6c0af039a010c335867112da32ac88986391e7a008c3dc8ebc9cd749cc6e283dd205e0fdc7358fb50d2e1a647d78f9d0c6e093475ec0ed056939ae6e2804320823f347fc841d1f5e3e343508f9d0b4e03b4078856b1cd638ec08481d500a200b40118ebd00ee01ac3a391cb1ea949ce88c86891f6944261fa91190d123f3c332870f24e603c472684f303363eea506c3b5170e283415d8bdf07ba3f9c5914a2f8b0e0f64363813b221128362c383d918460d6c93c8c570d8e04ec166910893fb1b1c166910d0e311ee611a823906f10bc65178a2b076a073408889d7038a0f6415d89eb07ba0fdc1a489c106ca0dac50689fd25020eac166886110d21ee43d2827505e1405e197806b20f528be4eb9017253a28ba80bd269145215c42c39016a53b0edc38f83f5057627aa94dc53125331b1428452978de63df438c529582864a4e38e90859fd6077a13cc811135642141da81cd25261c7c387827924e54a4e9348b891f86329c65d86530ae232ec1d783d90b0e1c1c4278fe90e321b14947cf3d196942168428cb6a4f30f6c1fb8365164542160f68a2ca02f194c1d783b50e0e213c7f48f43141a0f6c1fb836513813a4e06490849523192432786510e2202fc654421f8bf6087a1c5c7ad071526ae4d58abc94ff0f6c82849ab902229ac4d58abf24f22aa453f8e93251e2a42749c3490c9e0ebc357870310aa1e9c52b836515363a4c80b528f86d6295a853c111039129fe4d58abf102229ac32783af24f22aa485383f707ba0f6c54d8a7f10c23fcc947870694ff1b1c53f50a7a4f20ed45544a7f94fe429c3398716a52308cc157528f8ae2073c05f8ab6a5171abc86949aba4f22aa44088a6b076e26ac1d58639152126ae94589aaa51b17fc2fd8712a51749e45549269817e4172933c6891f8d26ae93c8ab724d221844d58abb15521c7c1db926715360f4c36383fd07ba29fc38b867f157126ae934880924f22aa41db8fdd135615b42bc8abd0a6e131c2cc52818af23c7a934c81114d64a2493c8aa90fb249a438f8abb157a15b432884c7250149a693c8aa9076e1c3c93c8aa9076e49a2944c0a720ad49a635687a524f22aa41ff8349039a04441808a9105ea0b3493447098ca615c4384528787861c42942c57121754a0e119836904b10bce1c3827505e54a062458473157149fe239848aa4f3204493c8a6aa4fb02fc93dc129039549e615f8abca4ef16242d752758bee01f2939c4f30b6149c615f90d69fcb3f9485d526f8472447239bc7370ff947862bf91e0a4db1b14935c3cd0e31478e1ed91e2a4d32a6c933c3db07f94996357920ea4c726ec284526186ca0fda92fc80724bb3fa492dc5791e8509a61df80bd03920464092807f011a09a48db52598b023fa492bc3d923c149562398c7aa49b13542d540b981724932929cfe91ff716141ec8ffaa4a319cc38d524d8162008a922c21704b149062b084a48fff1b243ff523b909e3fa491cc5871e8548d64258484a2130c8c8848718a44f11cc242520f859a4622904c227064146261d69188a4030f442c081430d92077c19191f98f5a1dc28fac5fd083908f630e823ca3e7213c3f084ae8de31b1c38c8f7d0de147c611c91eb81c20ab28f3c0f1052547967f98704a3c31b1438c51b7817a46da8ecc84f20a946de0e48293051a04948c751a78b0a03440ef518f8bf6088a8c4c2f50f4e2154382516d87660fd28abc0bd20ad453605e9208a28f3f0c2d851438d8a1b1c62a513d88e612ba896d1810949446e096830ca23319cc3388bdaa22b2164877c7df0b313e563638f951e8520461df8810967f094459f50cb8d8e0c8a860c58b2009214636682cd10a1429e1eb83d914fd427e1db83f49ce30f9473850818a52) (q (ReplayFast.packedGroup 6 0x1c261d78708a49701b492552f387be44823c9c5fb25e50bee17d8792a40f01349034241876e0902429c06f10a53cd60268f34a6230f647f78fe926214c4e1ef90baa623161c98281db0d7e04d4291530f8ada131c2ce4e5b8b16396a986c1cd039e0274839530b82620742984c587109e3fbc7f481dd260f0a74322530587b21c62981c23322393d262bf8f48a603161c7f78fe903b60c6438c52ff8af2166a85cc0bd030500be85c81da801f0264017800ea5fb160409e81daa5f7166c97cd0ad0e31143e1f0850ea5ef15442a783cd0d8a498c38c52f583ce025a32ec65d0e214bce022828b04490c9e2fb90f2864b0c9c1c18324a5e30e043f74793820e1e4a854c0552151467e232919e834f017c08281a702e54bbe38585a90e410bbe1778214a1c3438411652ed80ca03a2975c37104b1416e2f6803920b54ba601c85ed04254b9e12492dca0b7436482d8212801317b400452298bda48a2972c6150bde11443175203849a480a971c05510614b862ef90d88933111c24c52df8c7e1a1e30d8686a0d741ac38344998932425296ec0450bf60a2c11052dba1ca231a41fc60f107d4b661299202a1cf0a640c38315028e1d6687682288b7f17b401c90e7042505060c3807a81a707ec3ac868b045a08a406985bf02821cb296bc58703b94b5600880e8a2ef45dc86c52d38bb618aa968c06701d14b3e7f883f08ebb01bc3ae52cd8b0e48e47f590c28f3748f43cd82c48f330a6c3cc8410822f0cf418a8af0801f003c08b52c3807217b4966833a88bf17e4020845f25854b3682d90d8a59711340fa51698c7e45a2929c6170c61457e1468664a19f01548af84109caf185c72b5071a0e219827f0cfe124a6201a056d0cf015949ce0249272a593092431852c7865e0982841c61b210543ce31f90f2a58b0cc4369445b8bf2116c961c49908394b060cf8078a57f172c33352bd8e76170295dc5ef08ce18ba95cc77f00e54ade22790eaa56b014c0bd8072a5674364958d0e500ed20b641687cf21b11e6e849879aa55f15ec7ce52ad853a0b12955c5130681425e14d9096a5530f2c1f85197a32e203a0ecc13d03b120161de8804866b188c0378334a54f04cc0948372a54b08cc1b4825ea54717e42fb84f6a54315bc80f8706a53f081410182aca53b028c04e856b25370e4c0e75295a0ae010c7d0528182c2059c011527989be14f427c5273860e440a35cc56d24fd1ad635a86b90bad49c62bc925b215a166a92bc3e30b1a05a40f2525588de1854216415587c605540f050d78b1a055c0f150bb8b1a055c0f2508587c605940f04ffd8eda167a7f2c5650ac2148a7cec1dd196f1db42cd49ab8a7e3ff2179c5cf2226008a15ac27b05ed025e15a881113560bcc0f589d7012e49c2257c23305610bce04b82b5135632dc17984af18f2135405f90851435255e27884a2895f255c04b89ab056a20445b98cb705e60f642c384af2232320c2b88ddf1fca31f2257c9ab012e161c1ec8957056a286c4088b7321ae42ec1e190570e26029c6b5925518f611cc25d8f9d207e19c42a8886310ca1fd43a084f7095e137c0ea929b18f9495604b82b5135632dc179881116e6435c85d9057015e255c1e187131f421be423d85a509d247ce3208478a3d708cc1be51cb810203ea85dc3d9190615c485d884f1fd240fc63d511987861c3a4abc9570c730eec31c4f9d88e626ac04b82b521ae12ec3288f9c92af025c4d582b512ae02fc63c90d718f6161c23991099ff612ec869c6710fc92c4e2b888190e11255e04b82b5143630441ad881116e60eac35689ab12ae32dc1799057039e072c641838d072204440908131210a135486b8c7921a615c45898bcb23123dec166802318860374287508598f6161407c8f3d019231f409e8fff07b24212869c4b509aa31e463d87090b0a11cc068867523e532de0f681ef14350bce63f81eb14550ad604b89ab10220bcc15a81ef170e0afc65b4f7b87220e3411a91ea856b3dec5b982b50ca6434a881c5ff04490ad615a90d39fbe320a15acc7f16e6495486984b918f50ac615a83970561434e869856d10ae1f7424580a724f5434e2b690ba83070eec0c150178ada445485d4fff8b02495a7fec12909f13f063c782ae8abf17d411242f3812e0bcc7ee81290a920f0c0e181cb1f7e00ec05f855f226647d427c455d8e8615727dfc7230b590bce8048fdf05e53e9e05f90569f430f0c0e64f9d89163d5692987d685e70bcc1b48f55012e2c4a7bdd27d18f13d561798369164a204417983691ea93dd62a4912a85e7025c4d5881105e63dd41a48549225612d426a8f7b057e2d945aa8b8117060b34357864d0ae211cc869918910ae04443ee81cb014e122a7bdc2bf17153dd640889ab012e0bcc74183cb069207145c48c25197631641668ebd194e135405f912b036e072a7b5c0bf03953d5615f8ae485e72dcc6088c43059a0f446408c830c9e0ebc1a481c50d5e0bcc8694ec78b12150c2d54ebd8d5e1c24179c84f10aa1ec43d382f29cd70f741574e458ade4152602c119163b138c0874a91876e1c7c1fe4a2f8b0e0f643669294812f0ccc04b4a0d876a478a3a2c6af0de519161ec8ffc86670ed47ee42f18e420ffa173c3d51ffd09e63388745207d060e09381c8812f26ac408827905e207b41da8a0d20ba025c32492690306) (ReplayFast.packedGroup 6 0x2c34582834b162d04969f98c3e8187030c09281c8a837081c010801b02de0d1a10cc25b04b2024c317408b86de08640458258a3f30b341e891f8a7cb4f948ec40c5824a03129ebc14f27ad3df67be86f4a8331abc378485184ca2142a0bc14327a94cfe2c6933e83af04ec0eb530b877e030c985535387c24d4aa02c64f280950561d282f4818b03140e5539ba7360bd29b0cbb506962f1214fcfe926c20a7aa09c3a90e0d504623e8ca6a7cb0eb47f493e50ab23d0aa07cf851f06461c35393c68d57187c355540da6ca1dc43d69408a0c30eb4830540b84ca0eac39a54098d8e4d9aa03c57120a950163578702a6cf0b341a69366a76b044417a5399875641829abc3d927324782981c3e104660f642c3930326ae0cfa999d04f0c7e44128efc3b523bd332e9998ccb174e194466d5333a76a193499953b5a76a2e9232ec3c10cb9500e1e083a0821b04342b55401851a18fc9ffc5fb0cbd0c8e1a683228d531aa435e53b987b24ee29b4c23307c24da29fec23327f70f848245029879a40a29d4c3d327521b3409f910aa7f3173c2e98682a7ef3fbc7f48e92a2db1c848b653f5874a4f8a930c3db24c14ea62bf93a8a7cb0b349f253f3869631d29f8c3ad12d94fbe100820304b54dce9b98bfd27db19c45f853738ce64dca9f5c13f27a94fa6304822ea7cf0ecc1fe53e58d8e0a7a9f1c3cd27b14f863de92099fd24782830c6c707a60d3c16681c50b0e4c1483089fd10c6032413187ad24120ab29efc6150bad4f767f485eaa06308cc81853db87c208cc1b293db0eea219c98286450d7e19ac7e053db86ca0f642c3856503b6032409a831fa7b6143a0ebc3d10f523fbc18f81d7044e032415653db87364c0a9ecc35907e14f5e16c930290a30f3c339857f10a14f561e986cd22163d22838c5f720e14f4e16c83a0a7a319ac40153cf8bea088a9a9cfef1fd24d4c1cd8e92a79b17c431885cd0d794f2e1e383f09d270f6474953c9859a218443187a50f5a1cfc17a832302fe1bca98ec3d126394f1e2e186bca78b3f5491c520d809a48328fcc1430b020c8c8fc81daa78717c435e53c1808a419a9c2c6c727094efe1e6903ea7771b547c2539f8b0e0f640ed5301877a1aec38952d787b24c022b2c3d925ad129e253856509f94d169a293baa6df4e7c01f8308a68b4d149b753bd8912212c94253bba68a312a83dd07b03994ee61f88ff126c94ede3328f20a76b194c66445098aa21422894c26d016a44a2569c13f02762b4a9d9c66b01920ac29d8c5f70cc14ebe03582b0a0a719141ec858720a54e7e184939f04414eb69668b6ca75717ec33053a98d9a1c728b3c6fd22cd4476151911ca74f137c29e841709ed4e962e5866086373fa418d866b0c890c6e1e881c51fde3fa496b831b01921ec413182b282cb05940af8022a2e745cc03582ac86370f4c2c393050636076a8b9c2b3055a18748b9538da71a44624ddc9bb0a094e8e271856aa22f1aec88b53a18ee21d9c0d053538b0e0f647f78fe926a54e7e18485ff06194e760368172a73704447d0539990ce1dd497e5389a7120c2a14fc3cf1fd21ea414f87b0a72f156c284539588fa491a9c9c61f0da51cce3998078a723159c27c538f8b0632429c6c3011f4100be2c0802e8e231ca4388538b9f420c043894fb78b063eda937c15924dd0ee61dc8307051607421fcd10f07f1400e1e7900287f70f7c1fd5389872a0fea9abc6bf026a4d5a0d1c1a30ee14e1e3388c90a6ab0f642c393550c894e163628c6ca6d30f649b45383a59a312a0d1c76703454e060f2806503cd4dfe4278fe91e914df614d8f22a6f71c9478853798c261b4a9bbc58107b23d240a19354a6eb0f5c8f053738cfe33429b8c05f02e54dbe1aa8a22a6db1eb4192536984ce0ab482480c90cd64da496b536b80c245ca9b4cfeb0c894d9e09d8322a6cb161c861416782ce078a9b1c3a90e094d862ac87188e2f19cc3448f24853f0a7c38b535f842e0a429aec7291dd93fde2c18ff6a6b7017403281bc836306c40f25359a64221a29abd30526ab3fac0ed5353a60a16d40ed534f879a4d3a749c6451d264b5a9a8c6fd04d60e829a7c84f10b64d369809320852b054c14a534b829a4582899c53f09be44ca14fc387053e0c82808cff30e0d039e16b901081cb039c0725349882e49e29a3c11f025e008a9a2c35d06a628529a1c3cb06ba4b3c97e51178776445a9a0cff103b94cfe94081e4a67b0e6c1c880d6a677290c0a189b281cb039401153398236008a99bc1e5203205ca99aca1518da04f455147698ed21f0a999c64f17214cc616b8022861f4b74187532f846a039c158532d855e4ca4159532b808e11ba06bd02f01ae0e82994c06722e54c9e96790c2a64b105c250532386ba3bb280fc3c7203d4c863a183f0a63f0d741f8531d828616040ed496d8c9a25b298dc21b04c14c66136850ea62f481c110803f08dd4b4e133828e8de30f4c3784269a17209a2181c0350605439e02a90e6a583182496952a187524a82928c055258107de21b81f6a43f00e490f50e38866438a8e6c433239917ae1eb925085df17ac17749ab89be26aa8e5c0e123951ae625c86b883b316040ec52b580524ad2830c58720c1457602c915c8f43101c3d044dd880e1372982c58726093d261e98f48a48f00e4923531588720032927c61b249d))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf42b48563040252cc6e8860d053608ac20683170d563752206c5672959024e37e805b24460c542088603045252a46e84001a9561a2c12882470dfa524c40f90630002024c30490b11a32206c6a08d1500ba34b46a786fd0ad2158c100861f0d56178c2fd85ff1a8635246a6840d1a8a114c89c4d2d8ac6159c35f83170a4608ac14d91d11a95346685886091a32350468a83451a9e0c5c115829b08ae07d46a54d198c121bf440dc05b2446452c11684111b32367c14b94ae812700041238d3f04a235ec1ce8399067a158c2b3881b0c3e362c68c8d810a46140c18c91c90126315268cc5630732115ca418d5490371bf437d82010bae17fca4e4001848e0944a49881f20c6000430186091a310006a55868b0df6000440d822f062234b430f85210db534b6a55868b0822094469694b31b3134b6a55868b082243fca598de49037091c1288d7b2926207c831881b293134661ce8399048e094440d833f0dfa1bec2b382010bc6175c6be85ff1b1246e469681a70a2a13da40dc6fd0ad2158c100861f0f961aac2f184530bf617fc6be8d7f1b0a10346c44001a156091c12880012436346440d54b38dfa43da68cd21b1a3252c46cf4d19a4360c5c3778dca80030e741cc824704a20cfc00094ab0d161bf41cf94b3055a52d468c90b105361a1c6924d198dfa346414e86871b0d52d60488bbca9670e741cc824704a20cfca559493103e418c34586fd073e1bec10094b5045635eca5982af0c3607d496585d708a635f42fd8d7f21a23612a59d4b3177952d612386fd052e52d46c5829b0d0e3792a5ac251243652c2a59d21b1b02158c04984531afe35542d58597033a2852a58c6e50dc6364a90dc457243552ae40e8251048e524ca5554af8c321a322f1c6fd0df6080430085d6881b178c23e840ca957095412382510dfa15a42b1856704025294a558dd50d560d14a56c5ff09ed52ae12a824704a2365437e86fb07320e7410086bf067e529c2eb85ff0dc2374aa54c2970d19529e6c18317073e0e6430d82af1ba20a6c5de841f0126115c5e189e71b86140c0cb8d47034e34caa52cd831b2a1bf41cf85690df6158c1cc839d0402180422686ab0bae375419f861b062e0abc6e8829b1779524e37e85690ac60804a4f86010d56524aa4fc6fd293e363c8de90f71b31527e37e85690df6158c100949f0d56175c30d94a50dca36c2a52d1bd29471b946f254a19bb246f46d5549f8bf617fc4138609293b1bac6c44827904e526e3758ddaa9331b946c55493a926525e37786e31b3d524ea498d931b3e13bc36e8d9aa9271baca4994958dca372aa49c4ef0dca37aaa48c5df0bba36ba8bbc47d0bca45dc267546d876e51b2a47c27d0425523602c829921c1522e263864d20d55226308861d04b9438630490e0a8d70f342b7946aa90f19cc8345485875e193c835548383ca025a9e5c353279552062c583df03c951fe09d90c3069a4e82a3ec02d0bca1b5a9e0c2ff27811d563aa878c895302fc254547b805601daa3cc05500ed20b62418033105a205a811c415204608c26ffce23030a37faa17d42f24d551de3388a40a8eb15ec2ce90ad26094be62bc92f887f30ecc1fc547381820a429c4c3b1271151c629b859ea67f0f7c99f546f82760f4465b546d8e3e1c3a7fac53b1fe94fae16693eaa8d70ea497f92fb1012204c7f9874326c61b841f8511b85aa0d8c88d5469908a4d8aa33c3f1091e167aa32c6150849518e2cf848f27c55186856859ea7b30e949ec545f8e521972886c265221a17aaa2ec5750a52166aa2dc3d903bd5166362850aa8af0f5c97d544f83d6513a9ebc36927ad0fee1da83faa69704749a54ff787ae3fda177c03505dd395e2f88e56a49f01b49274ebd875e3af2069c05701a527f61e989fca36f0efc8db51fb826a47ea835c56f20d5509617e91f689c310642708022a6130f4c5dd50af87924c2271cc579215e166a215c515085538a671484331c713d5e29b94249cdb14dc4d04e699eae39a414d8e6ca8ab0ebc382545383e221aa440c1ef1101485e9a79284a0230ea4808411b8236485aa28c4ef0619513e1e592fc885701b4215544d8c46175a2a6c5150a99512e2e1842aa85f50bc43352f9a5f21672a24c57924d539462418e50a88f0f3483444e189c2048a7c3c43b1f0d51169a381cca2f70a6c8bd521789c6485aa21c3d9255d0c2e2f885f5061545ee306917aa883417c38252fb8af24bea99cc201267150fe2998c7c85af02ec011412385ae048aa1ec5c90ba6199a90bc2d7242d4afe2e192bea87700640875439812203ea99cc20304b100f601e9339012932de2bd8cb703b550de2b7856d159150d62619016a86715bc2b68c8ca6630eec8179331074150c603180fa9dbf0a7414c8edea85f1f7c2ce4f57853a0a647ab542d817e073a440c1ed110150ae7f99284a85315ec1e5876d8b3a1db40ee5427a59e0772a12c52913b93e762bd83cb1f39508e29b86f49627194c1d78b129d273fa47f7826707c23a4aa10c08d01f54ee60f593b88a13142482a5275a23249d4943541f852601248c750bfa17e1c3aa0ec5eb207225b29dac4df26214cee81c8706a66b1ab49da4329859a502a0ecc3a106520ab20d1c1d90a6204f40d14ad395a64cd2827c5ef209d42462ff86bc8d4f1a9c35e85c321212b4e569933aa7e7) (ReplayFast.packedGroup 6 0x207a9d5c11504024c6e37e86fb289937ae08a82490dfa1bec1008dcf0c4637aa2ded1b3022a091412480010dfa1bec10086030bc616f498d8deb1b9d4c6e08a8249048a46cc30185e3000208042de86fd0df6367c6f5c5fb0bad367ea4d8d968b7b1a7c30186fd0df61fac2de931b0bad1fae6c78da90cab1bac6d745bd8ad212d432484a10c0616cc2de802d08fa43643e687d110561d3c32a93ab0c0e367c6cd8deb0fd61bbc2898dc89b3f1abc6cf53ab9b2a01bc03d819f030e370c8d78d469b3f159c60f86c309ee14f43f58dd50dd6367a8d9c115048a092400086fd0df608046788ce90c4646cc2eb52e18dfa1be49d5865f051611ec66e803325c146ce2ff94aaa1bf13c4a284a4fa0c6293a183c3070f251fae37d91b2822b52dc3f581151b13437c6c090ab1b12531436e8d8aa98b1bec12150df8dfa15a42b182010dc6362c35585ff21bd52462b182010c021bf42b486ab1b1642ac9c9c6dd1b11437e3748d88a1231e4c07e421b8df64e4a08ac001022a1fac10d84ed99ee1ba467786fb0dba33e4121c61f0a261b4210dd0ab296d045610d868b103a1e2c83187eb0c1252dc37d86f9022a13b4121909107d3180437e85690ac608041f485dd1b921aac3718dea89db13b4121d0ab2922090c687cdaf0dd2369a527c5df048710ec12144ed8df61be48488499088e18041cf83930ace0c4c27d82932989045610d868b103a1e448a487eb0c1252dc1c98201215613b43008d0f07d2534c08a8a4e9a4b1b740024d0f80aa176c2ee94cf1bb611048dd84491ad6343a1f4cd2508820fa2692c6fd0ad2158c6de86ab21bd13b6a5b90ab04361a2c40e879122921faca4884ed1a4a110421d8da29a4b182431594c70d42368a276d4b72156086c3c8914900aa1fac276802d087601da276c6f91b5e1b746d98db10b5213b41b28724843701543f594b71a4a10bc22084430876532c85594d50436535aa6cd0b108225342a6bc05504021044a6086fd0ad2158c6f186ab0dba3792a6ad0b108225344a6994c11b59534ea5e8f34a9a336ec0fa8d1ca97b01341cf83932979533e2ed85dd1bb612646de54cb8822524a692d4b70df61be484887eb1a4a532aa66c6fd0d0d532ea48805508221824117831121520a5ca6586dd299a00b4a61d47929861d22a66c6fb1b6240f46d654cb8d12378aa61d063048542ae37d86f92121349602a87eb0c1252dc2088d25215636ec35094c305fe0bf46f18d370bba00a48c9c62b232651e2a61c0550822180437e85690ac60804a6186ab1bc9530e02a84110df61be436e94c2a97f0f9c1bb509185fe4242692c05508221fac85885e3297e208c8a491bb0c363494a64c0ed1a1952fea5f87eaa98742446f154bfa97e015420885e30c3612646ec54bf8d3a4b023f5c7eb215652dc129800119e236a401687eb297e360ca618791229251e2a61c0550dfa530c6ea860f045a0a5c34354c38dfa1bec30c903d0d1a0c4414b82288fd7530ca5f94b704a600046788d8300aa3744208879122921fac6d494c7805a51e23f5cd8300aa37442088791229246ec68486010fd5530ea5f94b704a600046788d8300aa36dca618dd108221a643c88799229209cc03b802d005236a469994c585fa3cd2a61d4b704a600046788d83298601a430d81f5085a178c23785131b5214546ea802d1a8e20fc6ae54c38dfa0e7c1cc82ad0d0d52fea5b8253000233c46c1839f073210bca5f8da9086a10e46db8dc329820abc6e8829b1b060e641ce8f2b1c3e351c1a38dd5063a2f043388bc6a9831bf41cf83990c3643560fa90d4a97f178ca5b82531b06000467894b90c363cd46e882fd1a6600a4867818d1ab952f608a845b052552e613985e300aa186c6e894b91a120a2c6e794bb8d261e62a5cc5e30c3637441398055073e0e4c05382930f32126434c8db6a96f52d4000825ea96b08042fa93de8a2f145c36853df8dfa1bec9ef54b18dfa15a42b186ab1b61355e97a8d5699fb009c0148cfca95f1bac6de54ab8dd633daa54c5e30c021bf42b4856304021aac30d86e51bca1a3c00254a78c2a097aa52c6dd296213bc6cd549d8ce22f82a4ac48321b1524e6d38dc72157186c2f1478780aa1bf437d82010bc6175c2ff878721561b6c28986fb0ac6159c36985228f0f1e1c37d8d471baa36a46e981870db600b403c85130e924de66e1906326291e1e37d87871baa36a436d84390a26370a3c3c6fb088610ec6d887871b4d486e3628bc2a3931be41fb872281271bec9bc4001800210bc2dc80929a9f353c6d384331b6942ae3758dea9a9f10dc21e8da29a7f36fc3728d909a5b36c43728d8e81270944049839307320fdc37c87231a3336843728dee9a2b1454733481ba92a364a206c313052508ae6c1839f07320abc6e8829b0455024e12a82471b06000421782510126103414d82991ba207d4690440d9b0636546a38315073a0e6419e842f073e10340fa82af045510366c18d951a8e0c541ce8399067a0e7c156822b9b2a0e4c1cc822a8127024c12a82471b0609446ca8001085e1f2c6ea8317073a0e6419f839f072652cc157822b87ee35741f78bba812709541238d83053652cc6e8400184a2091c12a8399073a52ac34580011b2a360c0498d4704560d1422b8dd5067e529c215422b84aa091c1288001294a52ac3458d951b06)) (q (ReplayFast.packedGroup 6 0x34fc08a90ab2966378c6f4840d0dd2371a115c05521c104561108d3f0456113c69b844f0c4a00f40008399073a36642118ea9022a0cf46a58d8716120c643c344238c3e528a115c2211a7e1bf437d82010456180c2eb85ff235a364c3758f668457003c2ed803d0456418c40f8f368457003c2ed803d0dfa1a743158823229208ac87b8dc6845700f498a923f0002363c6c98d9b0f8e43c469742219a7e003c3248001084600fc031845301de34b4115944b0441108e69f8605001e1a3c2ed803d0402108c675862b103a1a2c4178d7d0c4601bc98d84290bfe113c687482f853642a2340c0010ac6159c311918300de21c41988429085a113c2914423807a46f440e882f103e418c69f8605001e1a3c31d8001073e0e642b3947d21924554670868121e2108c22784f6a2ab0a5c14d875d19cd108e335867f22a60abc5794223a1ca51e2007c03d00021bf437d8201296a108c6d48dcf25ba17ec684931b0bae00cc6c186030c36374414d8d4119e200fc0318453001e088a6a0c0552465108e37e90f7084534de8a994c08847108c10086cb9b5617ec36594b0884700f437e85690ac6080469b94a1237a17ec98d86ab293e379485584229a6f2074345881f20c600f400086fd0ad2158c1008d411bb24b742fd8d0d26361aac0198d871bca452c6a58f2b1b8e1f1c8aa8d369a83207c83185df007a000434b8b25089e114c6a085fb23ce4b8423d802d21b135060008dc50f8e1ba46a04d3fa96a36dc95594b51b6e1bf42b48563040217fc35590ab1a7d4aae6de929b8dba1ba46df94c51b69488637e839f07321a0c344861d0559479e37e86f927fd46ce3658db0a35f00cca4a51ad8dd21bbc6cd51aba9063592310c6fb0c424b12874c82d1a110b8602482e09ecf35346e44deb89aa1c826d3c6dd1bd9353600090f1272134de6f190f11a6d350669a90f11bb534c633f8673195d34b61cf839323cd10362d4840c904f0154a5d440d8df21c82121c0010ad2128c96e84a0843b03c494d41179a8e360c1cc839d022e365201ec42f04861034000803f00c602541cf8569040200f407880ef014a008c10e811b227d0876000839f0726087411185fb052500f6217803d0486103467b8001007e018c04a88271a9e06e41a28d2c904f10bc01e8243081a33dc000803f00c60254a5a86fd0ad20e4c2b18399073a159c10092070c0248342f1931b0d56186c0969049104e13ec2008f67087a1a84a498d811a3f0a6c57e482789de209a67bc001007e018c04a94b51b52481c85c920c848700f4a5a82431b52337ea5a82010c024c6c6c180012972481a121c03d0882110c0008243240e337c37286dd294a42ac6de94bd1b91337e2b182010dfa15a430086ab0002481c6e594bd1b7d090e37d8da70d96090c6d846cb8dca1b746c790ab1b5d1a9637e85690ac608046d686010d5613bc6f284238dba378a206c201007a33ac30085630dfa15a43558cf9085e52d46788423081a33b2211c43d19de13bc36e8cf6881b00049038601073e0e4c0fdc499081900f637e839f0ad21bec2b18399073a0804201803d0bbe10ec352931b0d56175c301861b1a3e013c036806900c6108c6718347056e337c6738cf919ea0c7415081fb17862f0411886770d9646aa68fc03d08760804352931b085e10dc2198d1f19ce1bec37e85d70c36158c2b486ab19f233b4677800107320e747958ce3068e0c7432accf519ce0e7c1cc86549a3f080437d86fd0bae186c301931b00020e7c2b4839d0ace00fc04a822104e6347c0d791950372043c01180b9014a03bc89f8d7f1a8a34c46c885012275347e6da8dc701de347c6c08d338d2e01643cc4827a32a06e418646a5807a10dc21d842f0bfe17ec2e185df080644e4910804f00da01bc0318ce319ce33bc6798cf719be1824a608cf50c760a842de94c519f116f60fd86a5063a17048a78230845700041cf8569072608040788095014a0a4c011811b043900f6a5a842f0b7a33c40319221007903fe14e8b4c807b0004a5a85bd19e210bc031803f012a1bf42b486fb0ac60e641ce820126361aac2eb82231b06375430d800f1b6e10c46e181af0372351c1a08d95063208aa007c1fb05be02540bb8403073e15a407780f11a4234240528059004600f407f800f1a6516f621c8435085e00041cf83991b6e370ca628dd51e56351c2de91831b060c74a608dd10cab0abc14d8af08b7b53141cc839d22a60d1a08ad1832556214a000c115000210bc8a941418dfa43a2000c201022a4c6c2ff86230caa16f400091b3048a09244138deb02820454124824523660004100931b0bfe16f432a8623104e37ac01685630732374c6a3805300ee1d2483193151b86113ca418d5c828301bc0a08d9b1a82014c8d691bd0dd2366495b8d9282831bac6a681412292208c8de86ef1bc64adc6e44827904e37ae6db94af1b21209e2b38ea909ed19562de8115048a09241008d8f1b524c6c2ff86548b7b04541008dea8003045410080010bfe4c6a000d1b3022a09141248001040216f441386232636178c2ec91af25661a6c315881f1046418c8a490d11b1e05046a152b39b52351c016847d00a64aca8d7c06f0c4646bc25a862300de11bc21450d1805a4342413c1150402209c6f5c6012635209e6f585bd2366045412293ab0bf6365c6d58827149e) (q (ReplayFast.packedGroup 6 0x367e04780fa9b3716646cccfd11011365e403859e9b2b1abc7c14d938d8e00126c8c0012421363e05e90269b130d6435783a920aa462442d8383264135ee25d927e9aaf02fc7ad4d4da07219126a3c3df07fb1c841fe4d41a01a4aa269fc0bf03a134b61e68d2c9a6b0f0c0e8430d87620c32697c96d0c9a215c3ee84889a5b0e949f093e2861b0b541af830c9a4b42b42cc4d1189ae18ba687c0c70cc1340e166941699fb0f44a064cf787ba4332674c47b0829338613e92e899bf0f9485d41ff87ca079a0fec1fd03fe1cd2584cfe91fed2bd61e683f09077120477a482d80764caa40dc5df0876530a196c32d22611fae2e185cb0cc51f3603090148f8f014422080768f0f014c3c347998bc218aa3c3c02b030e01e2365c0552376439423046ab876a0fd2352c6bb22351a061d7864f0ade1c1a32ac3b52619178e23f92c288c70a445c444618bca46ba1f4cefd0dc63c1219ad16f09f10c5e26384c119450b1e2f3948e8487023c8a9422b8986132425e8cc083f70ffc1fb83b70e41030631f91050cbd00f659d86291645003e19a8001818200f40fd8db5001e178c000920d0486364417f8dbd0dd21b7c11542438dce1bbc115cdbf0c2636da0fdc001001e1804903839f072607ec223800e822f36843778dd681830304000800f241a0e4c1ce90de818300f40078001240e52f40608db708c218da060c22b007a00040079207297a36fc90682ff0dba36f201ec00f00024834903804d07260e7425a803d022e118c27784f1212a0c340dc809500ba030407c4117822e08ae007861f0bc5045e08b822b292e045c40d822b807a003c30080010ace08aa08bc03d001e10242268cf6807b003c3408cdf0402003c300931b022e524400785e30c361a84000920d0d02080430085630dfa15a4355811705fe090c25a8603240e09cc204803d00aa0b1c03b914910460fa43cc86a4822f003c2f1860100021bf42b4856307320e74100811719d24c6c355861b19ce0cfc67c83170ca9045e00785e30c46003c66f824300021b2c96e8625001e178c3018001240e09cc300803d0dfa15a42b182010d56186c35081170f0e36640d78d7a8f0f526402a86e50f323792365c001001e481c13985e31b2e361430d94a900aa1e646ec4681896a090c0008cf325ba03f2211c5910e410b1e312800f0c020004014811725ba001469a86e505c2365a08bc00f0c0200040138cfd05c2045a121c001001e481c324839f07260a4c0078001017a481a115c4010229088e68c8dd6822f342468886e51a05045617084fa801f0804111931b0bb201bc3118117296a0454038800f096a00f41158da9005a11f486c87d10e9e454c216846f0a2a351c029807503023572115c22300021d7414b8117022a003c25a8243007a1be411590d10fa21d3c3e6879d08fa00b434d82c7165e01ec8bb837b8a6e07c4a35422b8402088c98d85ff296a1fac111800123060cc48d94223822e52d408a800f007a088c34d85db06f635f402a822b10620a5ca668dac86f7003c08b803d022a52d4111869b21a2418c40f92c11b12527a111cda91b0600b42f2847d036f088c86c4117a96a0454007803d022e36ac6e7802d0bbe06dc6c282218c121a848c941b7822e080437d86fd0442376430d85d70bfe376c08a8dab005a52d46e7800f007a00043ae8025052e348c350805100ee1d243a590630f3a4c548dc82c70dba371469a83e7000a367c0db837a8443045ca5a8dcf040208846c2931b0bfe376c3748dc500de188c21685131a49088608b8dab296a373c2ef8115007a4b8a0d7c29b1a810456a5a8114822f003c25a824323cd045600784b50486045408b81af23ce33ca0d7c2010d9606bc00784b50486353411086e923ce376a110c6fd0ad2158c1008dc51b9217ec36e86ab1b9506be01f800f096a090c01e80010ac60e641ce8457068a108c11081af2906460c23f8d3b18a2355418e8d62844300fc01e80010ac60e6422b81af2906357c96e8cfe822f045400784b50486000437e839f0df60e641008dcf1b524b742fd8d092636175c23f8d830c363744157829b15e9045601e86fd0df6159c10081150442045c6e8861b0bae17fc27b85630732115c0fa92f51ab9045e01e85630732045c6d6868108ae07d46ab468184021bec37e861b0bae17fc687442380c6115c1a28095035e06e41a04117801e11f434d81168633465427e4221822a1bf437d820119e233d430d85d70bfe13b208ac00f022a33ac23e8691022f12d41218001165904560078691096a090c01e8001022a045c23e8b2c822f176c348866b073e0e6408b80eb0566346c3ae948d1af9045e324839f07260a4c682848104fe2e4a08ac00f0d2236a423e800f096a090c01e8567194e115ca56803d001e12d41218ca70cd600041cc820126364c5c6c1904905362faa007c03d1a7e003c08a8117296a36a467885e501e243a418c4117a96a0454a598dd11b5200b469f800f0bca00f4000839f073220b46848221022e1d7407682b2822f36546e8839f0732360c157860d0536045c41d8f2b033e370a110cd3f022a52d4a598dd11b5200f4000839f073242ac3408dd31b060abc02a829b08222bcc3c5844f26f104561108115296636b208ac2211a7e045437e831921ee33d218cc03d0ac60e64229915901de4bd46b041158442) (ReplayFast.packedGroup 6 0x196412594d122ba35fa2ecc69d0bca00042e0800308fa416431545c18d3a179401c827d232d145e0008db91ae2373c35085ed0866145c3038609000a18846c245bd8bda145e8528117822e207a117c22f0683093431b431984fe340212dca5715e63fac58f422f80e61bf41cf83990ace185412d822f081a44bc3e284f684b7185486a422f8c2a159c117825b22e2451427b425b845e000437e839f0726158c1cc86f904ae0c64157828f04b633d46e38dbb1bb20ce421f869f1711096e000851704b635b46c08cef0682371228bc001000635fc6dc827d05361a4c5a6425b80021a6412d8ce719ca33cc14d827d1699096e000843f04b636146b885038536183418ec055246251ea12dc6990ad2096c9ef85f309425044281425b80022384483827d0536359a117c39f0732531412d8257055e0e741cc90a3068e158c28b822f1afe35546739483086a1c346be422f863a08bc6b18de519f200ac0c090ce863b428c2b183991a9634ec6a28ce3290600ac21a90cf1a8606342788d28845f07e41178cf51ac200ac41f422f8c1e016c18e822f229e0a6c48088ff27be1b042ec85c10cda2f1a28bc39d07320d1c0008d730006359c6bb8d3d05361a6418e8bc684b753141ce839921460d1c30a8001073e0e4c8b891d5228a18d4996828f0bb2096c6b98d671ae235dc69e8d691aea0a6c306863b00b6100c2de425b8ad212841ce8399068e096c6bf8d8b1b0a35f413e847d0d8e2d9a12dc51704b6016c18e80051bca09f4a5d425b9a96096c6a4451795e22b8414d83388a0700046be8dab19d635a46d6834184fa209a19fc33f0cfe19c45fc433f97de19cc667433d9a6252745ed4339800235cc13e8dd8863317bc39086610cbe0a3424e85aa84b70a6c13e8ade844714ec36c421b8cfe2c7a08bd06323d9024e14d8b4c80e7024c6f780730dfa1bec1cc839d022e373410d82231bae185485185f309e248dc6a8920321f6175c69c82571b1a0d1c4268cfb063a05ec29f887e8447045c6e6821b012637bc2778da68437045c6e682230436096c7958d5084b7158c1cc81352355086e10d8cfb044600046bc8db3022e373412d8dd72146354402985bf04fa378430a85ef0c5d096e10d8cfb1b82088c0008d791b6617b401c81171b9a024c6f7860704421a848528d8d1046214c8a4851500ee014c6a8421b844636cc10d8dd704b637040008d790ac60e642f18d1301d64bd46b2425b800235e48ac80f11bd247bc68942239b6600046bc82231bae10ec2198cfb1b8245646f480f11a2646743118d8d0d2e0a6c16b4223800235e46d98039022e373430a90a31aa2086c67d84351b82487495d8d271bc233843c29149028e06046b2421b8c2a045c6e680730ace018c12b9195228a13f208bc0931bde158c1cc839d0ace149408b8db304363544291850310a636341a3831d18aa10dc21c8dd7031633ea10dc0931bde1b8c9248dd6822f024c08b8615043637ba08bc0931bde045c10dc6e31bad045e37e86fb0be643ec21440938ac60e643e591ab0126375ca628dcd0c3e3a3c37e86fb00c643ec67d85f3087236ca049c61f0126467467d40938f96354403994c51b9a00046bc802b00a6062422180790e8e1a2c310821b1b1a0c449f4407380e6368408b80931bde1b843738ded1f96373208bcda100021bec1c986f9073a375c08b86eb1a3237346f686d30b8646ca039c25b10a601cc6eb81171a32144c6e6407384b6080c98d862300e636840008d79044633ec0158399073a17c42f98ded1b66002c3c287cf262a373419c842b0681096e1cc839d067e1f2c19e407387320e74039806f00da0cf2039c06f00e6086c6f7407380da36840008d79044633ec0158d8d009e43fc3c891491aa2061c039422380c6096c11191bb0ace3f2c28b9165049e0c6228bc6fb07320e7419f833d0c26145a7e5c0010df60e4c37c839d1f9546ee111825b00020e4c37d86f9073a46ec7e5cfcb278546ee0498def1b421b846f651b39f964492111c25b068a088a12dc25b22a6363212dd1b307320e74113833d043635441138dcd000236842b185671bde148c281884d04b647ea8d9cdcd1b421f2c3738deea03304248da9018a35f0d5c6e4502189be14ec27b479b87360e4418442d784f61e6a059c0b305ad2c0605b9020937b2c044df835913792c061ad835d16010c5e2fd90f2845708ac18b8ca6a35b11ec26184b9062e32ba7f5cff71fd63cca8c9c3a528c51e0e1b18782a3130d249a9516f81c605528aac3a506ae0fc27cecf9d053a38e2898c58d03fd3ff61ec92fd0a563ff2882c3db2209446e1af8f6e8bd715e42f54fd787ae521a7b1cfd705363d8a887c0bd05194436692925aa20b0d7c92150f78e42477a874c3d925f943961ed836503f543861eb910ca1bf41542949114a1a3445434050cda0c6491a39ec73d0e0d432629b859aa1570d9453f4fdb800209f40014ddb873e376a548c3db1521343e687865e9fa340e49424fcb89e60c227e4d10f27cd3de61e990689ecf09f482d41ff81c607fa79bc0e303cd3bd699d86449ca711fc23e8e529ddf3bbc77a8fcb0dc23de277ac6dd0dd63e12777cf831fb61b947e44e51a23213cc7d04de39dde39447804ddb80020a3a6e9c4f30e25372e1d4896c9b93513c7f892a8901b1f74406448f891e0fc26dac4b90b39)))) (q (q (ReplayFast.packedGroup 6 0x10404981e9016203fc1258243012902c62b1839903ce010405886fd0ad21bec2b1839901c603ac06d84a50632079420e88e1168a2e0c0b285c3250219fc5b2868d170a1b6c3668de481ff0e7c1cc80ff0a2e0aba07fc22f013606c40d681e9012602c41118429051e186c07f833d1b0d088e04b856901d6129418c8b811abe35642408cfe83d3024c0d8839f0ac60e64030805f00ba520c0f482ad0102096a049c1b100c608bc04d81b10726024c80a81cc812706b4058839f0732092c1118db71b9e360c13e869f051e07d46e882af01250a3e6db8dcf0d3e09f46c1839f0732348415682991699088e12582231afe10f46c094c509de4e4c6c54223835a092c058839f0732088c15690eb01ff0a3c07f81f9169a2fcc19c827d0956348a0fcc5690ac6159c14c909681ff07e46dd80ff1a39088e1cf839903ea0abc0758223051f1a8434e8db8844715a4252831917262d3414d8dd91b76120468641ad808202c400080031ade06b421e8d6d298a13bc6bb86dd1ae906b60008d6f1ae2176c0018f47073e0e640d6824b1ace523468b81f504460ce4157829b17c106b60008563073206b4a418d52844700046b880030ad203ac2528d0109022e020d8c09b045e01cc000811703620a3c1118d6f04fa373a147c00119ca09f4679422380e608bc04d8117036207e422086a10002454c14741f99fb636e20d8c00103f2088c0018ced005606c4407422383f2000405886a123362bb20fcc1f9022e000437e8d6f1b6e373c678869f0bce00ac10987810f0a20ac3ce914905920b141f38297044611ec32c86871ba1088e0238393083a17241118d2100d24c32111c0011ade00ac028829900ee360c21f88530446370a0fcc117016215a4252831903f236dc6e78d090d3e12045c941f9822e0c642b484a5016200040fc842b19e63374240839d15ce23942fe931b04b910ae350844108c50e7635083190002118c22084ec863300041ce83191ae10e7613e827b1a1507e6000800319da341c91e81b18efa1a2c0d88d7f04064c6c2fe862083630154a6c411781621bf437c85f90cc102c6000839f07260a346b58dda813708bc000809b1ade36dc6d480b104e6045c67884350b7e01548a98d82822f0e7c1c98001051a09cc6b785ed007217646c182130efa1a2c2b1839901d6357469092f522ba10c43078dc3298a3752058c22f013636a46db81f9016210d4678806307261be4214942d257d02c6117809b1b5200046b785ed007236dc0fc86fd0df61be42b380b1022e199c23d92470fa21cec10a82df0d7a13da08bc567254502c637e856307321be46ae8097036202c434c866120823742058c3990ac63574a4180011ade02c408b847b219a1fa208bc0b108f6133c2c8854c81631be495f842a813707e400080b10006368c2f685bd1b76045c00080030b7a36ec30386971b4617b401c8399073a353c21d94c519da018c0dc8635247a085468382df00760254075824b1a3a35fc89f92190a2a0f9c04d46358002000c2f680390dfa1be43c287cf253636f42fb8ce90ccd181e34b80010006368c01c839f072609cc146880f0f02424c3ce881f237a10ec67685d91afe0a6c16245bd9b46000400186fd0df216f4676843b0c6a09cc3329333276211ec14b8dbd248e1f2434590a90c0d18d621d8001000600e437e86f920b6203c23d877d0182197c34582970bee42a4310cdbd0c0f1b743e545bd8c4200041cf856907261be431a40b183f201cc000839f0ad20e4c37c80b10c0e16f431086358946457a310c0eb244116f621985bd0c42158c1cc86351ac116f62de860508661a8400090e31a0200042b183991aa618d607592f48b7b181421986a10b7918860008d730bc63432303c073016208bc8a98606822f045c8de460788661a84000828f84ba2c92058c6a1000235a42f080b104f634148a98d7d051e33ac220802b04410a3e6be80011ad21784147948d01d6346a147cd7d1a9e03ac68d921907ce1b6429d913e816300046b485e1016233ac220802b0442454c6be40b1873e0e4c000828f051a02c46d685d91afa03ac6998d1a8bb300ec1ce85670406092c3e68061035a043c05c40b1873e0e4c000828d0076159c34485d90c3a092c79d87cd00c202c48d145d9873e0e6428bc1f505590a3e35086fd073e0e641478ceb0a2e186c0fa8aed0d0a092c1564517a2a636b40008d691afa0a6c69982d71a3603ac682428f88822e220fcc22f00e600041cf856907261be414784a10a2e368c6b48da91b561a840fc85e704fa17645c58b8111c62b9432584811a0a18d412e8ceb0c4200ac6d8880f0c0e1b0495e4635849618d22ecc5d90b8636a46d18441233a33aa2eccda9000235a46d5827d0bce368c35086fb0df219b42ec8daf0d7a0b7c10887810f3a0b241f387228cdb36a40008d691b5609f46d186a1073e0e4c1478b888c6b03ac6be948d1a3517666a794c50dba36c228bc22f0a2e15a42508001073e0e4c14786350bb2181c304866d0f9611f45c0827d1aee18846b347cb9b7e18846bf466d8866353ca628dbe8c6b00041cf8393051e08bc6b78db704fa11f434f8b928bb317942b484a100020e7c1c9828f0d3a17642198d4f0876000c7ed8ced0072203c03181b90efa1e04345882b0c6a120c68380eb0076347404a915d049635fa31acfdb15ce) (ReplayFast.packedGroup 6 0xf6c1ef83c5071a173c2e482030402192ca36827511ae226446d88f10d8e496c43188bd0f5a1c3c9b383f3043221ca13ac64b0baa0c5c1ed85cf0da61ab488c83df07b60f74356946d0e7a0fcc13a894f057623fa13ac57904021b1c3b4834f1b3a09d23b4c8fd057624d213ac6c707560d3c4fe82751e5d1cf6459894912221cf4498464b862e192c3b4926928791da61ef83db07ba1da23c4c1ed25991da693485d50b9e1b4c3b487890ca6001435786c712411e2635789268ed324e445c895312361cf61d581c50b0e09944fe4317862e1be41c983fd062e01cc2b1873a8e6f1cdc47c88f50c9a239239dc4d70cd11cde39b899b0ca2261239bc6530c9e2602399c27d1e991b6e07182ac831f080c10092ea82e305c40c8819b033a37d20b8c1711c46063c6fb417182e2063474846d98db21b6c0c0818d1cf11b6e36c8df702f2380236cc191033606146f841998332060475846c3811a4ce2343d00d22a919b62c0813d08c5199e14d871c86471be419142a18542242a325c8d70d5e23e213fc27f04f63b52191c3c3205d0c5e1da902e85b70b3419142b387c2099c15983bf07420b6416d80b9062d18d625d913c8c4318548df460784663dba2a6c5910a9a466451b454d8982131c518451782860d3c36483d1200d133e96781da873b091c9b542ed802e004430342e99dd63b943718ee68007000c174927b142d0ba61ce8c7305d20f0c63b856f00063d6c606854d189a07c40e581111b110ba600181ce820704f42958cb680070e74639854d189a253c0018aa5020607c450b80b7017a02bc14a8b6f045e0ae45e3422f87ca038c0f0410380062a940818bc718d60f941ce8c730a9a31344a780bf01c6318c0f0856d09722c3ca23866b05664cbc1c88b01020b04140e641038a9a313415c80bd16dd000e00181c71ed60eec60683bf16de0f0c63b81c70a9a31341ce8c7303de0f2c63186650ca63a2c95082ed05d23c741178ed48007204405f8c630a9a31345b783a7039a0e74639857b03de0f2c0e280a712a2253426788071012204c7f787d91fe61d0c0ee81db250a4aa402b8c7718d6145c25c80cd10021ae4389827d04ee49cc001873501e213641ae81031c1610bc0168732899f0e74639856d0af6153462681ef099d18667f88f32881b0d74954439d873a18642a6840d1ed650b41e183bb142e3134606835718ee1c8c1bb86af09e63e0a206c54d189a186450b881116de318c2068c770cca194c31c8c0d06ee1c8c1ab8f7e881b3e841e1839d1ba610341ce85a520ae3e8437c821d09d11036728839d8a9a313430c839d142e20445b7894f0e460d7494a9057015e103463785890b56135c0768c590a72188455281eb1dca18e4a5f4621a502456a206c40d154a0ae47388bc6873b285c2d6858b0b122a9400c8c6f027a0e7230cc81116de3f7493d81290a9249f41e180a718c631dc6358571250a194c23988570fba122c24684b5081247f2303c58b052a037c0f1454d8666285c2a68aa5076a41740e680a70222181c63981ed24d2318c2b68619178e0f5429b92af01a231aa30cd0fd069214dc2b681ed0af625444a6859b100e20244058fef1fd21f643b381a1034a04e409b8565260a191436086c318d6033440086b90cee00b42f287368c0f1534552860707b21c7c63b926910223f0c6318b6f250a213c7f491e11e7a31ba303c54d154a0ed43038333142e07b46398fc307ea16bc5e386890b1231ac63780190cfe04f476546078a9a2a941da83f518d63fac5e345fd8a56166a2f3c3af0ca602c22b4c3b5039e15a40e6454d929e0ed488981cd02620f7c2ec8c6b0b1631cc2a688071fd23fdc5e380e523163f742c6817300d631bc2ded3d1056115361998a1707be0ed44a785d90ae61634637854d18d614ac93485bd0b3117660f39381261916f625c8c628ad352040a592f28a9b15b49348c628a2f1924639856d18d615dc25c859d10121f647f986b9014e504c82b8c76862f099c18b44ed84ce41bc18bc2ad204e0c5c14644cf8b3a12e463544a5834a1da41f844819fee31aa231c1eb079610ae9d081da881b04f40e981770a0200641cec5010daa14c43628ec0873307ac6e4437f9fde3cca19cc3cd25f50c9e357835928d10a2626b85b085070a0c14483a0836f00b421a81b682970274021814a863310e491f430583ce0e340e742c98b160f0c0e681cf252a44840f2809d02950a3e193863f0d66199a049c17b01250a1e034842684b742c48768146848707ac8d7422f808a0a1c1829102844717bc319421d8c82028423c421b886a4e520fcc4290b9611e20f4c0630f1106c6024866e835b4b6c41241178ade15e497d859b06fe5102058c56f0af21cf2049c02b00a601e2039c39900e6024c05840ff86a24ee2058c3932391024e039822f012602c407f821d19e103fe8a98d8300e2000412e8d6f00560e7c1cc8d37055e374414d90cf15e614e42068dc28163024c11780730002454c07f807104ba045c0d6840d0dfa158c1cc86830d12186479b8097016106b61cf8399055e2bcc0d6821b1b0d06b6000805503f20a6c6b9851d2991045e2068443073e0e646c08d37055e045c6e340ff845e454c69b80ff073e0e64157800119ce097467a81178d2e347a07fc21d012502c66b186e31ab5026ea1587be8127026c08b809b0362)) (q (ReplayFast.packedGroup 6 0x3c1446e84cd0849034e01c829906760264069877c91ff00ac3a3807691fb1a2c07590b11cc923e60758e5491eb43b4917474d8d2e18141018441236218ac02988231d4e45240a5807b1d1a06543a685151e1d23c63758eea91db1bbc78748e98dde3baa472c19503123a340a58ea691c3194c9de48dd8142124c85948458ade1abc422905491b70d6c35788471131139e1e1871285ff107424884e70ad50bae17f9066800f00b4003922b0e9201e2159c02d08720baa08ac40104a204520a0c3e1253e099c156823902820aca276c6c3255105061f08267055a050483743c187c2099c15682390df20f0427693d3017113b61e086f907c2099c7a884ec91af15fca2c48d3a17246da141c0010505090e1d28242845746b411548cf8af249b20d8c0010361105601b841491870d349f5466f800219ba164c32305911f361ed911a8d4b0ef4352424b84961f32413c58728b5125e1cb8826843b125c10e48c188a6456245fc34f279122f69c0933683b30f840ec42798b0609e2428c3ab10a122e61dd9444915707bca14489f8406506a44cc3ab280921ce1e89366904f0e7c99e46c3a6a61ef235ed259100d123e247859a86ff0dfc403468d8a6e02c218bc6f92805005600a829f840a080410cc3bf221d005600a88bc815b209c95440158042081c00a80ad0042237410182010432236c1b6889903de07ac4788873011a402412e88d7059a0a7ca108ec701924804476429f8b9e1724688421984320db444c4219804223740f5887306d21b0a00ac0ad0b92080c102801527de3b6c3618219085e3fe4774829b11a60db415783e10d790056056802111ba081400a88db06c20c5c14f850f06da032444c88e907964aa42c29340853f005446d836111ae008446e8317015a234c1e483f10f7a3fbc7f48d2d11da495c44c8213a60e159200ac21300420c441bb801511a60c442e985cf0406175436986c71dc20a6c3468f22802b0c442e78015040a006c2ea801f0d7a1b4c36383e51ac64cc2109c02111ba0da41b788db062e235c01088dd27961ef47f48fef059a0f1c056821311a61b1c14f421384060db444f40ad869202b43618872815b0d7401088dc806300c40568212912f3c0c77b847d1e3522263ec8d7a8ccf225c45588c5071a174c2e49157285a198c333888907c2081a455c38d112e174c2e49157285a081c451866307c22224333487b9dbe21ea451c8cf057e22f244fc6db1131227602d84111e46452c78a46678b9e17243334897a2ae0082444d38b1fba0dda43fc34b059a505243dce5d0536398a43bc30106ed21be1f0834690d749743de460786c2181a426c203040a081c9fc82ae907f1c8c72d482b83d64d0a413c7bd1fde3fa436d47cb8ade07bc1d483591a8241523d5d05f28b91e8e76485aa8ed309ec90f473d8ade4d8a399d3b50f791c0e29b92708db715949d986448d7b21cc46d92cd11311a1609a850681ef12d407b466d9fe63912325c57b0a6e15662b7859a87e714c4336436d840608141f286da862f0e941d388d6861315e438d4275879a3f8c9f14219a67202444704207840e234c48282bf122d081e0c788dd057a23d20c7c2b905762592010c5d5062e0f6c2e786d304ea063c1ee83df078a080c00d8021040e0dac1b6816d112e161c45f886f0d8e04ec756829905364a4a103c201062e0e340c78207043109d60c7831707b60e34103820111860dac10cc1330611063e18b83db031e1564461418f862e0f6c1ee855911fe236c0c782750dfe08642e785c90baa1af432583f30ccf4fbc99c80910c5d192e1d7820304023d94399829b1a9a1c0a2acc2750dfe086418b83dd07b6174c2e785c90baa1a1436986bd0ba6172437f86610ab2234c48b864f1b25156610186c71ec50c862b79454831f09d410c831707ba0f6c1ef83c51132227c451889d059a09941d7818f10d60d342ac86c706411566427870924d222aa13ac219062e0f741ed83df078a09d444c88b9113e228c44e8265059a0eac44b818f10d60d3436383210f464e6a190cfe90f521ec419085590ccd09d610c831707ba09d4469891b0c96063c45f464b87b60f7447f88fd059a0f1443b813b069a192c3d590ca8c970f6c1ee88ff069a0b341d587a5273509d618b83db04ea192c39e87691fd625023b4c02107b6006c1ef816d0baa173c36983c50ed221ec363813b1d4d1da60e282cd28165034439473d831e192c18b83db0e7a230a0c7c08d031d1cf618b83c5118207143b4464b862e0f142c382750ede07741ee85d30b9e080c3468ede84eb1cf40e2831707ba0f6c1ef83c504ea1f2c32585d50b9e1b4c2e9801b003e1c7c6ef868d01d2209c4a089450cfe03443628e74904f0714166940b11d21f2447647cb9272248438f8ddf125624b43e4c67f01a228ba13ac275126207b4199887a84eb071418b83db078a09d43e58e490f911f2e18b83db078a0fcc36187c991861da6166940b1179192e47c832912a509d60e282750652192a39ec587062e0f6c1e288610e7a2484363871d0cfe24aa39ec31707b60f142e985c90e7a1da43e48953048249a433147c98f5621842c386c70e3a4d9c33f88888ed30c5c1ed876910c2161c18b83c51e3d1da64a9871f1c92230a39ec3330f56218413a940924b6223a325c8f103da21ca13ac94903da21fa10cc6ad062e) (q (ReplayFast.packedGroup 6 0x3a3430b800f1df206bc0028223036210bc77580091dae4b9c07941af82fa38740c58e6500a201d40a480071d1a185c0078ef90bca20947878467228a3c9c20a830309063b5c72a804500de19ba0c5d21d00eb05f470e800f1df2001c7468f05086a01d477580091dae062c03381ab0cdd062e0be80fa80eb05f470e82c11d4e014c0078ef9086a05240038e8d006e01d43a4906323723c9c0c58e55278206ba0c5c00f081e3be20a4c17d1c3a001c746819302f63bac1608ea6800f001c2808149031638720a4c1491e0a003c77c802d086a07a4753805304223b5c15490f11dd63c9c0c385e900ea1d2483190d908fa11fc00292e71ca908460a48f0503d23a9c029800f1df210d4016861700ee1d24831821b23aa00120f4c0070a02185c035842c838f48ac3a4414988a2001c2808852800f001c1548ed70292071c70e846b0495071e0078ef900720b04753805303621f443a792251e1e10e40c480788363003c77c92251cae3c3c98a8f2682931d7400381491c3a116412541499e0a003c77c800705523b5c2f682c11d4e185c6b18053086a0524732932905460cb43b081c71ca905260388145819203ea003d15302fa38747758203001e3be4217845508a201bc8c18f0f1e0a06c4188819f1dae05142f18e550632052c3a38ea722d6014c0038148828b003c77c85ed1c3a067c7328051028906be24d8ed682fb11648a940d38bc63952007c00f01a63c5c278817d1dae0aa47878eeb09ea1bb4793417d81a6084478b411580623b5a080c24505c1034e00784f1001e13d479380938dd23c3a026c0311dc100d678788e9080200963748f26801f003c01a8ed70c0205f473281011e2e3a342268025227e3c3c26f811511d100960f486231dc21134301805d009a034c14380950a0214541288ea722763baa007c0351dae05f473281011e2e3a346b18e1d0052003c012842f0882110c84a8f051e1e12442668286804b3b8470e8f1701260a3c012861b1e45024e70e8ee100aa3c5c78282210bb601dc00287470d1620bc47f90a8804b18240d7400f82023c5c0128f230c0a003c002869d0bb600d476b817d1cca3a343118299051e18ac78288232292024a012c1011e2e00d476b817d1cca00941228eeb03ea1124476428f888e44e2007c17d1cca003c1698f2284b73ca417c8f26801f040478b80351dae181434b825b2292208c1478f05088218ac2ee800f1e4e091477586ef09de3c3a147c04d08b63c3c37486ef1e4e3bac12282ea84b7040478b80351dae3a3404984991e09024e22092b500f63a9c0c988711dd500d60be8e6502023c5c746803500621784770825b1c3a024c00285f9058a207c849923d101e0bbc72a82731e4e127c076828f1e0a1d3479142d781da3952162c0311dc23c5c3118299058a0b4e31182ab224d024e70e80311dc23c5c01a82090d3a0b1c3c290932292207c31182990f32024c3028ea71e46009496385b6853310bc89c425b80623b8403391c482fb0a640be844d1c3905f614c842f02fa3b5c0188ee102023c5c746803500a243e428e825b0e92452472a80052126208c2fc849f101e0bbc1398f27051e0b1679186050d2e1e6214cc17d1dae00c4161425b82023c5c0be8ed71d1a00d41638785229200c477090f9256a110c753924b1e1d05f60648e8d04b600a470e82c502f9096e12d8e1d05320b16123800e8533096c70e80c902fb3b8414c81011e2e07a430d8f2305621a5c1628eeb02fa23b42268d1482fb3bac77081011e2e3a34753834302fa0c5437589e71e4e13bc0df42c584a22bf212dc601009a040478b8e8d1ac6096c0c9817b032a3bac7538f0f10e23b84858879122921f1ca3c8f05085e0bfc2888e6684b7096c77082c5001e112412288e91e1d0b1612d82c3a2a63b82080ce8d22f239948cf8e1d00520b4c77080311dae013484d806d1d4e05ec08090e7256a3bac3a4825321321d8c9e7421180620b4c77040d3889a14fc143403181a638740188ef9233e3c5c1088f050d420b0c73292cb1e460a6c07582d71ca90b0e0698e1d00623be48cf8f1704223c14350844d053242c416b878d1caa1e746b582c504fa0012108c0d31c3a00c477c919f1e2e1784460845f1e46001414d869704fa18ec24e8e6521621e2c3c6882921261e7432c8657058e08441618571006a362224ec0d301de3872018c0d31c3a00c4732849d01de3c1224ec0311cca034c70e849d0bc623e224ec0d31c3a018c217843321163c5a018c0d31c3a018c0188f05239a461478b403181a63874018841181e23952018c0590bda034c70e827b067602643be80310d1611fc2088f05036f230479140d38056237477c85c11e2e18540db8439086a3c3c7828ea9243a3a9c732849d01a639520dbc5c11e2e237477c85ed005601543b08e55093a399490e8f050a0606dc2df8f2308f611f4139918d0009170646e8ef90bda0154304843b0b822404418800511ff0a5c96f8f2291bb00ac02a870d1e2e178446e841121623c8c73281f5085e111c1108f0491bb00ac3c5868b212623fc91e82c7085e39546b58004893b0a642f688dd058e4ba40028273093a240478b918d25ca3c8c78284350a05240602a843b21521a2c47f449d88f612740db8f0491bb0a6402a8d630efa1e143459149082208b487c8f230c0610bc21c84351e1e) (ReplayFast.packedGroup 6 0x458a00fc56f0a6615dc25e8d9a802b00540108205040208641b68206803718e41bb40158042024c39185c90ba60a7c049866100ea008406985cf0406006c2ea8201003e00549f7825d011a00ec341803f0b5e1624368863906ee227c1c683e1285a03a439b806e807f03c40a3403b807e00ea0a3c29f039e0e34426401580ea173c2e4862f012210bc00a4115817e134c07e40158b92174c14f80930cc200842e782030baa080400a818f040e21341c683e1285a1b4c39b80051e963d84725860f0639034e01085d30b920a7c04986610e4608047908ed904fa0052049c667064501e6364800680eb08141008021118a08644514021853e008201fc03f116600ec44081eb111d01be1018fab1f9e39cc7b084ab054101860f590c280a3394c727403f9102514a01dc8a51102258201ccde31ca620ea01bc6c7000d00d6362800680633ea47ff402589be14ec291400f8a8244da006c6c523c214c47be400b9eb21c2c7ae4007800e3c5c0078ef9001610ec70e84331e0a230479184371e1e0094775800d0f1620a43758f291e4e4bbc0028817082100360038f17001e3be4005843b1c3a10cc782800d1dae00fc4608063086e3c3c21780310a2a3a9c44e8ee10c46091c89c839d0eba02543c18141240900c60038f17001e3be4005843b1c3a10bc89f400d8016003c77c80071e2e10cc782843b1c3a03c472a80071e2e003c77c800b087638742198f0511823c8c21785df0d2e0032012c0071e2e003c77c800b087638742198f0511823c8c03184371e1e10bc2ef81b901e2395434b8b3f1dae0036916803104f61e04770879d0c464ab489c8e6480170094770800b1c3a003c77c802d006a208c8a490f91cca019c0068007006e11bc3118038806f002c70e800f1df200b401a8823229243e4732881f20c600dc23082d6806f00140058e1d001e3be401a881f20c600342278f0f262a3c9c2fb8035103e418c0078ef9000e3c5c2ef885f1d1a002c70e802d1046452487c8e6521260094770820300f60c644728eeb1caa040419d8ed6806b00d478780251dc2001c78b800f1df246f4791861d00163874016800d089e01bc782803700ee1d24831908f1caa03ec037861d055616dc04e842d24ae03a201cc077006f014c21685151d4d00d60038f17001e3be48de8f23004a3b840058e1d210600143778eeb006a01440298e651d4e0cbc2db4035800e3c5c3748f270dde3bac0128ee1001638740078ef903ee3a3401a8ed70bfe040201ac27d243d00960038f17001638740078ef9005a206a005c00d000e3c5c0128ee100623b5c0058f0508d200d2005c00b000a009477080311dae08040038f170c12003c77c86a121c6473472a8e65013a1e4c03188b88017001c78b80251dc21824007800b1df1009600680071e2e003c77c8061006e180c22984571e0a3c3c01d8039000a11f47b38ed7048e36442ff80248073001c78b800d006e114c22b8f0f0c0a3c8c0038f170dd2096a01bc00d000e3c5c01b86970d3a1a8479180051e0a3ca431f84691e1e1ba479385f70e1637ac32f4037801e3be40038f17006e177c863862a806f001c78b800f1df200dc01c8e8d1dae091c8788f2711e21004793800d000e3c5c22b809280b3454c12f400d801a38740078ef9000e3c5c527881f0e92003c77c800d1c3a00b40038f17237a43e479181f51cc900ee0038f17001e3be401d803f1caa1da476b400d801a0b0a026c2d9163900360038f170c12003c77c804d1cca07d4791800d01de1a5c72a90e31e0901360078ef9000e3c5c2ef91cd00b23c1441881b6801b001c78b800f1df203c40758f05239a3992005c5df001618ac40f906308c2395447e881c8017001c34e8f16801317443314007800e47fc70e4007800e3b840078ef900163bac00484391e1e00c476b85f525b100260058eeb001e3be40038ee1001a01d474680791dae094c0048055035a1794026407980aa17b40d6407580163bac0038ee105520452026d1db00090026791800d00163bac0038ee100aa002476b82a91d1a23d4463400d800e3b8408a800d1d4e002c77580071dc201540078ef9005a0aa41298e8d02f601e43a4874720c61a2c8dc922f1e4e3c8c9e091db1caa1b2c002400da1463c3a005c0071dc201540078ef9005a0134005878b0f22418c8a4925100f23c3c0c98e8d09e60034793404d801e3be401680071dc210e421a8f0f1e0a428c90e804d1d4d002e0038ee100aa003c77c802d2562002476b80071dc201540078ef9005a01d475390a300da3c3c84693151e0a3c9c06985b30bca08b4005800481a7003c77c90d910be11f423f8e8d000a0c1c72a4075800e3b8402a800f1df200b418a92230b7608a430690d9052e3c8c8b4800508fa3c1490e804da1ce3992005c297000e3b848b4937c80130134003c00f1df2185c003824f0492093470e8ed71dd600b4004842f087210d47878f05214648747538e65030e051c3a4909300161f147934009801e3be400382491dae071c0048e8d001e3be4003824f1c3a00b41268eeb04923b5c10190f90f0e3994753921d0296034c7824009801e3be4003824f1c3a00b41268eeb04923b5c0c992290f0a45240a38e65243a3c1421a8008800f05240be8e1d001e3be40038e8d006e062c73280750fa21d3c0a34075831601d40be8e1d000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc431484450b0e103a229c1ad133a22ec187898e85df16242d584b50606091c0a2840312b2256c40888df12ce257432883c112d2415c05386290ce2122417786a28783100c2028571246a4a12183c71f0b590c0e2c4924c851f0514039858920ba124c84e4249880e0922123c247051e12dc24c8306851f49f418384b708a60f0425b8307051e0c0c4c444b7860e12dc37f83cd09220f9c39184d08a0749f44be430386063cf2270cf6b017e255a268cddf132512de25b8fa7133912de1238982893b135479e444781b601bc7b54307828a091c4b58307012e162c2234307828a091c4b58307088f4934292839d0a7625c2183c1450b1616244548971060e34b422340258b12009224cc28f12f5120e4bb828f131d11ae0a1931d216e141a229c88b051f12fc1474415a0222182181c247096a13544c1828f12f50bfe039856a851f160c20282fe8023109421385c300221072144c41d2041091e1448145079a091c4ba84911e7a264a123c453051222dc1238289082a201449b8fdf1bbe224c1218992848f169c14488b7079a10541478fdf1f42224c18181eb22aa1ccc1234415851211ac24188b7112607ac20a448388d60a2493d9077014e120c4ce44918a5a0db2241c145080611fc454889b11c212dc457447f8ae205142018407080a07142c387b50fde21643ee9285090e238c25b88ea882b22dc4ce88930b0e0d7420a446b851e162c2d584538512114a234c52d0a722232230c61f2271114e25a84051ce224644c68ff70cfe160c3f24447910a4024492428f8a7614941ce828f0a92111c0f584531ce2204448782b911dd117e0e2845b8b0e1fb2147c525051e117c29d8453088e11841f1845a88c30f041e682c90c72265449785710d0e415203cc31100f1117e292854308a6162c802845b8daa001c1ce86c7128d114e1ce88b088a31b1c001428f8a4a0a242a4853b088e0a3c4c94415838a101c20285710aba0b12144c2890796105440882bf11d5111e1ce888c8633192435684e6851f160414790b7289d0a26144831905920f941e28415057a243220ac4050976160c208d0d3207d0a261448811057e23ea144c145080610143268571075225b442b87dd0512121218cc1450806101445484c508220c6445d4411915e0f0c0a288a9098a100c314840f277e11143dd8866881f14e47ee886c85df1f5441e4289898a12ec4b7414589ae0a2417783e709ae003c0a288b1073a0f04292886d0b623f7c39143c18a620e7218cc3a90ae20c621cec3cd06d901e636a807886db101c36291e10afe26ea18cc64d246a25b218ac4bb1f6d092612487f30a0d0bbe18a8145063206b445d871f05dd0c660a283150806101418c881120ba49a444d80a7115a15c419dd2850ca60c8e42b87dd09190c660d68315828a229c150c4d70513162c33441d58806101445d88b70ae219343388583090a1f8c256414583aa0a240a28fa712f5075626b81450512161c20283150ce23fec43188650fea1d0425982a103aa003c18c831d9f4e25f218cc4070d8a1432150c14509ae003c18a86711ff610142c388650e8212cc06482891b3e219c3ba83d91f4e0a8218ac14505123e9c4c142a1910e4bf44be42898a8e0a241508145062a0c3c7ef8892862b3f7c44542a1828a1c7c26b800f048e07ac4ae830f12cd091e150824713260c3e2c3840522110a86150898885ff434c9df42c3a1a63fea150c58707b20bfc97e4145828a0b0c150824713290c1e2c0944f05ff14c43b887f5051d0b0e2c381450542091c2a381c51312264c7fd886105fe09242b8897c848f14c412382c2860704cc49b42c587524aa2161c1c5080e10142c085310f661fcc1474145828a0b0c2a382c505ff031c83c856109a218e420b932520e21e8a162c1c5080e10142c382ff12b6259c162895c85ff071482e91c11022029c17f8129110d0bfe2018407080a15c43f687d7109e1234942864d11ed0b162b882c485f30ccc44342ef8a8e0a22176c08f03790bae0e28407080a1fb43d9884f10c24d8c36f9304828b22544c7873b0b1226542a384d7011e05141ec8fff10ca1d0443387750b0a101425981df0cfe04d448e81bd01f60b5e06e80e100dd0b4e4338ffe858b0f647a7903e8587135c1f382ab8a8e44aa150c5890e750a561d493630dc24aa2123c295048d09f63d9827c853f1b1414a850485333e9c4ad42958fea218c7ff428f880e04f4283427d8fe608a213dc35d034216d4379425b8a6e287a128c6ad0ded093e98086bb061d092e1f08233055e02b41cd83492605084e7f78fe90425092620284070f65091e2a8854f04531b1428242238cfe3eda10dc3bf1b1d08461a98355069e27ea052c3a9203e4d8a028c19323a6029201cc03900a1081e08c8192840b15bc7ea925a84070f341d4946b0ade0fc437386ed1f525122100c5790b3907de80c856a83eb19fc83441e9a2ae3e9c3f59286838f038c15841b98ce2314a0dbc5f70c8200fa00ac0150781052e00a814a8363005417641af802a17620d6c0150ad1064e00a8b0081670054059418f802a19520c5c015267d05f600a84e082cb005485f4149802a4d1a0a3c01502c9039600a829481a7005407240b9802a4c32049c015250101d600a86b480df0054839405b802a02e201fc0150bad008e00a8022807707b4a37402180b6) (ReplayFast.packedGroup 6 0x258c10d88b50b1a12bc31c8932895f05141ab834b112240144a5421b828a26442728407080a07142c3821b01921594257876e8437161c0e28145132213942038405043619ac3228861095f1ecc28a8498843705144c884e50b7e213c4c583a9028a3fac48984af12fe1264942870711e6192410d44af828a233493e84af11220d444a54515828a49f405f88911eb614522dfc349028a3fbc96b894b13163ccc9a9891289cb051427288b50b7e258c2e78999058a1ef47f48145132e3fec4c545cf828a16fc4b184e5116a161c27e85b592660e9481489970ce2262a14cc4f3053113f626f85b50d764c040998f5b1ad613f22dfc1450b7e170619988908b7f47040a284e5116a161c0888133126651fc4a585bf09e23b941b288cc8b7f051420188cd06ca3b8a289c4f509ce10846b544e5828a16342e084e520ae0f341f385bf022216340a2899907520fc43de87c11fd21d9c0998129126622440d081350b9e454435f85130e31173e0a28999080613cc27887250d5e3e62289c583131513960a285bf24ae252c20185131de2051492b894b0086163436380070c3e13d429086d303c6139423f45138a2600da2e4c65311e516fe2c681450b7e17060d789628b7f0f9c0a28fa10e4a17042df88908b8314fc78845bf87ce05dc991925723ee0dda2ddc58d0ebe0f7c82b8fa1029607922dac4df0d7604cc2cac53d09f515a605780928a4715bc40881cb014e134228ec407080a07142bd81ed01b114561ab89328a2310142bb84ac8a0f16340d7412389c6058409142498af615bc124449189821662235c35912650c8e20184050646504a0c7c491031e051419981291fbe41dc7ee927b071e0e3405b80af0a1a11ac24c89870ada266224cc1450ade15c44bf446b814e05142018407080a11ac4cc897f116a23cc0e285810ca61fb43eb848c88d7029c20384050aea141c0e2846b04921fb43eb849888d715d44b481ef08d6255428881590a2a06ea0acc14f02b2064a28ac08d11a114461a482288a0f141c45d450da69611fc07281e08a0f029c05b80af017a1344072822f0a0e256c47382b91211141e201833b11aa23ac4008f5f1fed0cee2018405067513462018405096f226c19d88ac8933100c20288df0932256a248d27d031d103e0e7838d08fe07841828153081e039223fc0df01b6008a235c40708d5091e9ad81e0831f063c0a28891048e15bc44a856d1f4e221a1cec38507c607840f3815f0ac2064c0288452870b037c842427d81be02e2124c407080a07140f780d88453101c202859b070a201c1c087ec831f092409f813d045215d40c7839d026a229c49e83e303c211fc4b4881101be036c1b688df00de256c13e901688ff0f0c03480b888d315bc3d5905488bf0e941ab8385880e1014247838501b1063e09e857508061014934818f115a15b482e80a7053f0a7c22f8598831f04d40c7918a88bf2034243418f80d2063a14cc4f51de10926114845f080e15d428387f510161fcc7f987d908d207c42488249053215b41234249a4d2101c2ba85070fea218c12488ad20ae3e84057806f01be421423f4249a0ae029c7d083c3080e15d428387f30fb2100c202856d091a1924389910709e6369412444918806101424888bb114e15bc934881120ba22b444d80a70933194c24644918aea12444b486390ade2044491859911be0eb425a92850e0e256c324942d017e0db41c6924103cd12462ba84990922166224cc56d0ade0a3a248c595048d11fe7a4893e88d308a420385750a0e1fd4405859b0ada15bc234847f130e49a44b4447f8aea101c28387f51016166c2b6859f0ff21dac23f89670982257223fc6391f4204440d0847f098249a44bd447f86b624da234c2290aea101c28387f510164bdc2cd445f880e15d428387f90eee07b49cf445380de072a114c1450afe101c4c5845310c61fd411444538d8a051481b8996881f1584028436d81be111a0d7c3b507be06ba14fc145116a12e4457427d92ba12e47b5895a848f09f41c2836c83ab0a644b4414583aa05142018247081e0a7c4b883330c722234234892f06b6114c4ca86af1f2a251c1ed88c906ca4142229d05d0e3e09047288d6b1f1d0a7e123829f081e0514199863908a6117c29684070d8a124428283d90fe221b4450884106b61d1222fc09711524d5c4424453a0ba051420184530e3e09047288d6b1f1e3bec22dc52d012d114e4bb88bb07b2124214fc1ad048f07541238145080e25644af852d0afe1b1428287f110820a7c45386391246114c1e283d3059224f44b490c10d5e220c1ad86f288a7091c0ea895f028a12444ac429f83aa091c4af857f080e05144ac852d053d11164319304881f07542bf8587035a22c213ec407080a15fc13e42ef880e101422d428fa4d2261a0eac53b05de06b42c485ab060e3f0c25a905d014e0a3c408840f03aa22ba207c30f08fe263a147c589051e49344c143038d7e0092147c5890b5641741818145051e25ac20182f90c5214e4207428f8b120a3c2d5440f9de246a478443038b12051420183030b5612d417781ad060e025c2078987130618a431c83331252221c1ad86af0a721bdc22287bb1091103e82e80a7076a06b425a8403080e10142298571090e1f5c207845f116d103e20284030ae2121c3ee87db0fa6051404b84071a5e)) (q (ReplayFast.packedGroup 6 0x3640a28999048e22d4058852502d2264436285310afe22447ee833302520e3c1c683bf077649ec4b1934b11e624cc93580e50d5e21844bf8ff30e1105a606c8145048e22d417780b10a4a16340b481af12c60c8c448853906ba25cc191858d035e137c31c818f24ae0bd427c837722463e12123c0d9028a02c42c3824711220b8c4cc833312c60bac93e849885c703640a282e2848f161c17780d9028a091c4b181eb06ba0c3c4cc88050b690c3e06c8145048e258c0f580b10a7225cc2c382ef08060bac24c84171df5091e0a280d9076a0c3c1238998861f051406c83b5016214e44b985311322415c889842103250bbe0a280d905de266418788b505c7415c4cb82e313150c760f593f4861f051406c82ef13320f0c0588fdd112214c429c8991051e25ca0b4c0d9028a02c429286bf0d8e482c0b4894a85df03640a280b10dfe1c9419988910a62264427281450dfe1c941da8247828a036431c81cf126602fc24c91d9038a0bba072c0c5016a02cc072824685c7051406c830f017e25fa13bc19320ad088e2f885ef09cd036606c80b10a4a15e411182770a6614dc4bb889502524d244c3856d066625a489989ab09be101c202863920ee24ec8918e8306b244d445d81c503de157495442779fbe02c429b853301b2088c442827710da0a3e0c78fa084ef02c429b889311163fec33884c110ca1d042884223844614dc2948fdf1119088e294899481b302c406c822284933f7493d838f071a02dc057850c844714a411142299ed602fc0628119081d088e29b888d051e140a06cc0d90af215bc20384051fba41dc93d9133071a0e8c05386ad21761c1442787ed038a02fc26840a58696029210dc1270236060c0c9815b03ab01fc0de40d9816214dc06c418f8b1a137c090813103164a742108022831716340c540d981620364443818f102221d432983c0831f036418e888681b3031ca16926910ea0e341d183bb110621f406c8597031e21b42c69381088e079a0c7c3cd0af215bc2038405038a1fb43de884f058a0c8438382e304ee1eda06cd269110615e42b78407080a036443681c503de1fb480040d9a4d2220c1e6942d071a10142c6913103ce21e444580c9044502c60c7821b03aa08a405880d904920cec9098874867703647b58249110e15e480b831d8972222a124cf6b0ade15e42038405063a0cec0e282490fda213c7ee83a3077e0ed438388df0ca6256a19dcf6b0a450c768da90ba81b3036419d804b024204a418e433b93560484098831d9106092443682f98b1a11fc0c5c1e30ad20c1206cc56f0af2101c202926901b207143f6884f05f24a1418e89ab03150c7627a91330317204443a40b18452062c05842f589be16520c5c56f0a3a03662b78403080a49a40c5917f014e02f405b80d8831749a42b78403080a41740538043017a0366057818b096d02c62b7851d045202c40f88639114e248c92b8205127902c62b7851d045215e4203840501b20e04058946b114e163417a895b017e0db418242f58ca6204446f42298af208a417a897c863336642cd42f5891a204480b88ee851f15bc83b927b014e0cec47742298ade49f44469269285a257c1dd81f108be24ba0eac18f043607544ca846b111a0c742bc848d1f42044409982f5125d0756235821b03aa0a3c1144299a8c23fea147c5bb051e1be41da840309be470482b929522260a64057802309ce144c27b829f843a1332147c5790806101c2029057014e0a3c0e281ed24d2221c2b687ed0fae224c2638486851f415c05385790806101493488ad0ada0a7a114c1d50a0e22ec147846b112a086c2b6851c83ab11ac10d857903aa25a444a81f10632261c2b68228863307c41e68579063204440998121026224ec1d2915506ae1ef43e087c320523fbc3b387df0342167c09a83890aca12ac4c743899176163423f81e286334d24241899c83ab11ac10d8fa103aa3e9c1e685790806101c2028319071215b42cc880710121fb43ec84850c92139c27a84f31b490e2644381f10b3e204c27e874322aa24a218cc3cd022215e418c888703e213f44948357074a455481487bd0f823fbc7f487672892068435f813512f612ac25e856512d622b429e920a863315b425c888b0af207c4114c35d045107562358fa10222086c2bc888303aa256c18c84fd12460bd61ad82f4863312e44ae42f58ada100c20384050b32201c40487ed0f4a1f641c08389090a0c6417a41d588f60752235c46b02523e848e0896888d70f9c0c7846b095e04a47d081450a7e4dea235c21b031e07bc23584af9fbe2652246c4b9131111ae1918fdf11750c8e8d090ba8437063c0a28991043611ac448848d12c605147ef899924fa25fc24c927b028a029c05e85c9064512360a2818f1322086c0a285c108d705142358999095e258c40888f3091a139628388b4891b05142018407080a07142c3926912fe126432987ed0fae1234053905c895f05140f588b50b1a07fc48982b9102223ca235c1451f42415c94a846b12c607ac45a80af0b1a024c0f1812108fd11ae0a285bb116a49a44bf8997061e262a222c8730f5a111210dc1451322139410d846b11220d741aa835b12c612bc4a5446b89ca051419984fd08d6258a10dc145133205144c884e504360ccc448835512960d6c257c7531265086e0a2899109ca) (q (ReplayFast.packedGroup 6 0x4a1460a872f16ed0bae0f3827b04b650cc1758bcd190a15dc29b860885d712e4175425b83ce062c12d840b84f607b455584b91559096e0c5825b190a2aac7f58bcc84b7079c25c818b04f62ab45e783d90ada096c14ec30f053a4aba187c5371c7101d61de80750e1d0bae92b86b4852b0a5464584b919250a5626084c7190909ee50e81f58972287a0f3c1e703ea09ec17586d30c6a0a5418783cb0af61674409874322aa102c1018bb8881715ec2ce88130e860f2c39782030e122d3a1cbc64d28250c3e31a8a8115160f342bc859d09ca20244098a631fe61d0c05e941322aa192453c935f14a10a564fb89a30af217e42ce880910263fcc3a1829485d709ec0fa81e705d60c3c2b684fd0a6e464c5d7430f85d609ec18783cb0af607d40f385910b3a511c40588130e7e1d0c8aa84fd0a6e0d740b086ad0dee1a5c5db42eb84f607d40f389ed0ada0bac27e89e4861f09ec0fa86d303ce2a044d1856d079a15e42ce88130e86455427e8a7884f707d40f38579179a15b42ce88091fe609ec5eb84e516862f5c722872f175509ee0fa89e90da629f41ec81e70af22f342b6859d100e3fbc0ed81370272202c3b3880925f241a430585d71206140429b86c109fa2eac1ad8bcf004f1f640e2856d08e6033433b87b309ba1e84058846b0226102c0d28027100107d60fa86d303ce0c3c13d85ff072e50da2ffc3970ada14dc27e919315250e5e29b82131b2d09ee18786d303ce15e4a23859d0cfe201c13d82130af2167440987430bfd09ee0f3830f03ea1b4c1e485790b3a204c3a191550572202c39f8767100e3fa47eb82130b2229d45308a970a6e496c10b80030432058416a8361072e1e6c356811104f50c3e36981e7061e15b45558feb19090c3e0f3830f0af21674399c213100d0c3e0f386d30af216744038fe91fee2ab2026c04d032507d60fa86d303ce0c3c399856d0e6f3fac518473383ce07d4369830f11560344374430f935a15b418789ae8ddf1bbc56e4731943a430c62240a98ea202a2397c0bd1eb5155e27292850ca6155c40c472d85722782384c3a70dd91bbe1d486ed8a6e0d74a3346eb874e0f3498f46e99fae28fa370c3a727951b7e0918c148da7062c0f385e58b221c9409185e483eb287c4f48a1d03ce15b41eb81f4860b163409780df01b602e4229838d016e024c0f241e783ce07bc0f8830513461b4640882b913410c162c892570316048c10883770e4a3dc40f1c58d09be04bc94e80df01da114a0c5c5910da607da097c58d031602dc18241238b1a048c09780b7015e11fc04981e2825f1634091812f05f311fc18241e783ce495c17c81ed155a29f455585770a6e15b42e4c3d70cfe349438d42f9943a27a450f85c1135104be1dd812f0391079e2c886d103da079c6228aab0a6e1b4c28981f72865079e36885790ada171c2bc85c903cd07de2c686f9250e415c94a821d03ee0be2369c72507864a5488982f88da315e450e89e91416287c33f925b08e61f92365c5370a251aee3398c928d6b311c12d92708d1f089402480451a691a1e111862e8cdf14f477e4669a4b62842333c3b31f910a36a12828c8cb319c44f7465786f20fda2dcd27117810d0e8a9865682c7454c2dc8342809b058c0264657a94e17a612f85e904b1065e0018a0700762a5a0bac1751be6383c0cb8e1484e3170c13846558ade15b451c463b94a23f5c53045fb852617ec14646358ade15b45f6461d888610dc713460d898e3f5a304c59b1612201a302c06d22a117fe1018ad085d715e417545f98af250ba230c461226917a62fa862e8bcb495c1bb82111dd9178e7d2868f1f5517867f783a9056d17761e593d88bb30ddc1088ee48baf15ec3b645d5814611e2108c5d7042217522ebc21106ba0d644fc45d594160d6c60145d3879a201c9a688128ba326ac8fa91328b9f0f348aa41e78e36079c33f925b177517261eb930883cf496c623415b82b617220b0c7292231034e2c683e503ce07940b080d28b93054401145c78a6e34922e0c3d501a20cea2dfc28d052217bc3ab42fb8d8e442c92d42dda15a51c2004c2fb05ba139c2e380088b6b440c3c984e68b2b08ec43742c987c60b222b4c3e50591042e08582ac8abb0b641a3455987c24a42291c6c718dd147639090648a2b1b1c58545138af24432288c56d198d14369b688628a0715242d54487890e2fe2061c3bf018513962b7859d20be4a12268c6c716d512de363921a89671b1c62f44af8c9a193c5c74499848e2ba2246d3bf1595043e0878022890f3fdc66740b181621ce2242c0b10e59120e05887fc88d702c43fd445f81621cba223c0b10e61107e31486f4807300e46f144178b523bc20c7c18f18d9103e3358f78880f0eb4a454405831e31c2201c351264d0ff61da83dd07f90f064f88feb14750e2629b803a8703212c35c433b8cfe12e481d41738b0a19d40688f330ee618d2085c10b02e50c861ae848e82e701ac0b9430f897219fca2342f58d26511a177c4c10ce2511a175c59d10261d0c9fa42e38982521215bc7bd100e213c1f885590dda1cf2123c2d506c24c0a0dbd3f70f79063e36a803682d3125c15b414588fe079a072c0c90965036636f8704816303640a280b105de091c45a80e50df20f0c88c92871fba1acc44885310a7226444b984df0b1a15ac20f81b681cb) (ReplayFast.packedGroup 6 0x32c28380cb004e079414f83651346155c82b9157014e273c32889ef0b833fec7af86b88aaf07941b280271346032c14f89f71022273c340884f1fd214767fd89ee86cb032c01381e5053e131c2bc856d03da147482b9157014e298c3288a830d721f6440483650b31147606581e5004e07b414f8a8b0c9a2044531868110ae1f7482e80a70a390a7e4fa81ed0a0e2a220f2c0cb03ca0a7c3af80c90af20cec2dd8123147e29042ab8a00853f079414f82bb102226842e089da853f07944da85c1147d07960658507053e15e401381ed0ada455c0f284c70bd6219c3ef82bb1cda16620f2c02703da15b40f284b9159d07960f285790b32178440345e78b32204473645e19fd217822dcc4c70d95155e1d6941c8a3b1ae4541451389721b2a26ed0ab13890a7e26e8027102207b42b6851d154e0a7c289853d89722b4228ec1ed07ae15e428e9285109e3fa47fb87190d8e2a7a28ec56d14de39b453384b90a25137601381ed1022032c92b851d053e1374568451da156495c52d84dd1fee3f4473644dd8ada15dc267c4b90b91120e2bc8d250e290b6e09a82da816302c43e84329810e0972186c3b5017a0864a0f917e85d70f5c194429d81020972147d2711c8a2a745498133061908ae3e7848284272b1c2608ac0804f1a2401380cb042627b45f28beb098251c44038fe91ff6496c5409257177d084e109856f053a3fdc7f588670fbe08ac2cf8537147216ec4d6422b8ade13041158ac7051e333214eca31198217ac339853710ce3c343ef853d045651c2109c3d7042619fc834830f0a99084e1eb8a31198219cc18740938a6e394478840278426133c04984b9004e27bc1758bf48427032c2678093004e141c25c821315a217e42f3421387ae12e42b68213053a2902109d2850426213a267c093004e032c25c84cf10222e72267c811097215b42838a6f13b6117c29b880903b63fcc3a984dc880f15b42ab429f8a6e26da049c0cb004e024c14f83b5080e16446a3440795122a2c54182e31022298a14fc0270196164487b80930ada0a7c7eb81e4853f0a7c0138406899720444d044078b221c8429e8f1083cb14dc4da4093812615ec01381e50a6e27dc31c840683cb024c26581e4880f27d420389e483cb074c2b681e50b723f8426744cb8196009c1ed85910a39024e01380930195076e5b4803b13b5024e2bd856d0b3a201c7f783d503b604d479988091fe63fa40e98fd7260a1afc2658cd5259a415429b8093220a30d22fcc537135d179632c89f48bc33fdc56744dd9c8a2d62211c63906f10a7e14f8027084512064f092851499113e326865113c50a7e2c884d91e0d009e013856d053e113c24083d720d20cf433f85350dd1120629b853313d5113e26184c70a6e28b214fc02701961be42c891ad09b2470482b8efd09e60a7c27343658a6e268a013c02706ca131c25c856d0a9a2fcc567853706090d9626384b90ada153429b925724e231aa049c481099d009e06580930bc2132c1b285370b3e202c3b388071fd23fbc40486890ada14042c8844f0bca0f6c3a981fb06921374544891517e62edc2bd939f0aca19ec9828057026e1b0401344dd8a6e167c4038fe909b917967f484cf09bb3fdc1098ace86cb14dc344856d0b22113c26e83db03f60d947eb867115ed113e2278f0c8bc316ec0654093812619bc29b84cb8ada079426586e9100e05d62bb81748b6b19c454144dd9fae19c42dc44cf951200ec5e344cb9fd207947fb86e883cb268c4f78fe113e9024e06586f907be16343af81e501b6024c26f84190ad649e423c8641008600e2235c3a707522e5219dc3d706750bee1e982fa849f0ef412741758ada36d20b8c17102e9011602285b485c715dc17140798a0201e222fc1ed0c950a360f885ce84f70f84303425b9e5a099c1d9828c84430d6475e41e78796133a081c1ed0205062e22082208197096c0f380cb08d6062c0f88a31097a28a20c5c46b031628c412d8be5079209ec560857b06fe330c27e8c29081b455410987bc8317096c23580cb03ce12f45ec83c9145215dc1bf8ca903163fac55b43058af61ccc2cd40cb84b60c1423580cb03e207bc4d640cb819611ac182825b081a2f945188ac119860f242bd837f8ade0dfa206c0cb08d60c1412d857708be0f2c265840d0c6a0dfc5f6440d87963ccc7f787bd22aa0ae420683a918621cbc5ca44cb879615dc4f68a390bc23cca22fc9ad150250dc56483c906fd083e2bb84c10a9a2b1c666853706ba0f2c089c56f09b9032e23583050bca2b042bd825b17ca0f244bc8a31085e079c1ae82bd09fa30a41d29155099e40a43de87bf099604e409b867d0cf23fbc7f487a50fd21f9c0ee944901961b04223845f0226083c35882f68bcb079c235825b0bca17e41e584c117d63ccc7f787bd09fa455461745f988d63fac4f645e583ce13042358305158d13761d4848e88d7096c18281e7097211ac0f881ef135d11ae0f384c709722fcc235825b03ce0c141e684dc89cb0e9c19044dd8ada131c25c8acf053b14dc14e446b8a9a079a1bfc3a9064314dc190427b8316179212dc1e704f6102c12d81e724ae0dfc25c8c8d188a048c1028c1286ff325462382050dbd0bae1d786530d1909ee12d81e705d609ec2358bcd15563234642837f0c9511ae25c8c95155a192c4048ff31c8a)))) (q (q (ReplayFast.packedGroup 6 0x16e685584c70ada16e4081863a8b831b14401835b0d2e508a2dcc4c70ada3f5c5428fe117dd02a62bc856d004e02a485591dd0b36201c7f78fe90b72040c53045b995aa0c1636d82390bc102a62b68027060a14ac08180a915110c1656a8bf923ba0c12283c3db0c1113f623986710959133e5b58815172d091607183df0766099c796911119ee0cdc821904121e60914969416182c220545f7446b834e03ca19dcc8f067603241ce44518ada133a215d25b02c10cde0719173045d0cb643384b921dd084e64a928516ed080e1c285e0806b1b5401a410387b2040a0b0cbc31fee319a054c6c528ad009e0b080a9042613f44ff8027226226b41018607143a4fd43de8fe9009a496c507421382c202a43038a1d0caa28e406c82038152181c0b08a1d004e07bc89889ac81b30ea41e6857928d6080c15b87bf1fd23fcc06c9448841f0d5c2dc41d18ce24d520d0c3a7074a2d5a0b0c02722620744054816106ba06848ab820f074e0e9427e8b56841f083c0f883f10dda1ef47f7821303e215ec8618506852721ac9e541a1815207440b081a0841f0f1c1e58a9c834307c42bc83cd06fe31949668ac882c31644013860702c2455c1e186f903a207c405483cd0e52446494385f70cc609bc0d0820f074e0d743768af508a2084a107c1f117262e345ab85370982464a0b0c1d1015215e41e6816108d60a4c0f8820f06fe330a149c42b03a1058630385910e56009c1f08267077e02f4100825102c20a4c00093510c7e404c354904927fa0cdc19692531ddd114602687bc88570f340f886ec83a3181c054802703a207b421543558c72304a0e8c0272262181c0548355155615ec0e88451052a51c20e8c6070a6e009c14a81d086ab181c054802706aa10ae8988aaa86ab02f41df8607015214dc2bd85c1188a04ec1e88355214e10aa2e0c607004e455c0a094330192510a2dcc351180d11464038fef0e62430c22882bf18c5155e82f86808a0f000c2608c5c89cb42ac52c41d183a2167a26ec66d101112163818a9c88a329b48618b66851f1ab414743b98ca23282054c0a90b1a07fc01343218af20f3419042c3812203f2054c0a90586181c4d483b9136a455c205c2bf13410ee64d489b70772268415f89b4877326a42bc856d04e626d4263839710b21f7c2f342ef898e15e42b686710d721f5c3ec8fe9101220d481b85990dc61a8a161c2ef03de02a41dc82c3144a455c82b89d5014e19442e08a1e85870ee482b80a722ae009c054854d0586102c32885c109ba19ba205d157004e19bc85589ca8587455c2bd89e113b611cc16143b985de07bc0548635144a289c40889d50d020e264278fe906cb3fec50f434393c21b8400142ef81520bbc40380271fd24c142b6804d0cd23f8422842ef8af615b42a6859c8507013450c41a187c243d2054c1a1015207c42b681db8a6e4bfa0b0c3bf017a409c128865e8153204c3a188091fe6201c7f481a102c202a40ed4251877e099c05e85fa83b709440f883cd03b645542ab425189720d920edc4fd03b50806133821883b70f340f8856d0dde0e5c2dc41a18c0e02a40b081a124be2a620b0c1db03e20584054856d040212e42fc92fe83b7058430381a18ada14dc2bc859b081616620b0c16103b620247f9856d072e02a401381a122ae0afc0f8856d05de29ba0d0c1a1057e29da0edc16103e2204c3a180a9004e076c375915714e9076e0f8856d034215e41e684e503e20dfc53b41a187c20efc13380bd0432409c0a0828301ba038416c930b0045058640480a90c0e05847f987d903422ad48ab905714d22ab4053867683434a144088a6882c302a43038ab2827303740708022815315b42bd81ed2192141c0f6857b100e3fbc8618003098e202c39f88091fe61f64303856d068616841cb82bf115604e409b816116e2236429b835d0342076c2b680cd0d72489c019848501510686324869d04a2139a0b0c8091fe607b42bd88071fde430c001856d072e204c3a1880b0ece1f640138591077e099c05e8219204e0e2469a8111009206841dc8160834319240f683cb22aa15b426388ab0af63fbc861918f0a6e247c0f6856d18121ae491380cd006606821c4c1ed079645541c4901d16210d0e283860703da15ec4038fef2186000c2b68fe1188d06861bb82110342069409c813700e212143a38077085e0d0a33ec233223e143a283c1ed0af619f428346b18e521a3694387eb00e919f601381ed03a3201c026c3e11fde3fa49fb86db072209b411c806f009a074233dc37d137a3bb2303c0270b22182c303866f0c6919e692d8a548cdf415c1ee905109fa19ba33bc6510d7119be1bc80450c970f7482885e10f72020407082b1055a522413786828c6b16441fe80268c170f74304d06522ae1c82303c02707ba178411c816b01c20ab4158839b04de0d1c2ffc6cf0d050c36133830c8bc30ed482e91130325096e05e825a8b7315b456e85b9154d0e261c48c0e8aaf496c54645078ada43221b2c4c7159d08164e18fe713fd0796423905481971abc5894027804e032c0f2820513da07b42838a80840b081428380ca840b0d940f2820522ae276415d8a36840b0d940f280cb147218e44ff8205141e42ac4e1436583ca009c0f68ac70bd621847f9836522ae0aec5364365958e2b24340881114d90a7e31c8a9283cb) (ReplayFast.packedGroup 6 0x45c0ed8093015207c46438c4511863e840998c12815300ec01382450152318c62286390af2083c60383a5205219c462e40a98a5615e41e986cd0152154497d4245998a321c8ab8213857e2e3a049c03b03b6024c0f881ed01722aaa049c1db022e1644394809283b7045c01d802703b6084c12283df0a560edc2bc803b004e09dc12788630fea09ec2a89299026a09f40f0427b807618e413d424f8d8a093a13dc52b0af21b1412788670fbe16642608c5d118630a2127cf49206e3172122ccc518be32f42608671102a218c3d68c5f07a612cc36585531f6e18e40648c2b05b6462a109c0b903b700ec0138213049e00ec0ed81ed0489076e295857903b615449ab80a91539093e561878918bd084e08b82130076093c0f684e4849f00ec12790ab2382415c057806f04f6219c3ba90e914b109ee2f5827b05ae08e42de427ba6ae2a02127cac703da4d5a109c03b004e42ac59441178076009c08b81f103da084c6438aab017231144618354842700ec013821304ee09ec295824f18ca230c31c8c30849f15bc2bc8811049e3d2462e8b670982434213dccc718be20441e98cbd171e40fc81c868084ef331463188c30c7230ba127c56f10c2219c7f987df0d0216642608b8c842702e408b81ed0076009c5618213048b2a74461829e84272b2456385910a0e29b4340884f1fd217ac1fe8a80822f009c01d82130ade331c08b8639049d084e01d8027048a14ac0cb880710123fa47f98f49042609ec0018c6504ee311213dc03b032e204c3a188071fd214ac14785eb052a32345f68339051a1afc597827b18610a5601d81970a5620247f9828f04ee18e401d846918250a3e64580d91999084e013803b048a065c4038fe91e9220247f985910426000c63285eb0d022efc8b68b668427045c01d8027048a065c4038fe9051e33342f58212851f045c01d8027048a065c4048ff3100e3fa42c8828f0bd61a042838057168d0a3e2c88469185e0d7c39083fa848b331c6628cbd05c620445c741178076009c08b856f286e3334663813d26aa19c46614117807609142958103032e2b1c56488091fe6045c5558277879a504c3498e38822f040c01d819710123fcc2958116848b009c01d8ac307b233142c882450e42321c18786ab0ce62f9a017c3d10d9200ba127cc310172230c63240a99e9204fc054424581b2331a08bcac90d8a0a3c08b421380ae2fb2101c5370631076e0818484828f064c0e740b9870a0e7406d80b908a601bc1c780b70326051c8b041a58f2e0a020cbc5750bf9058654482bf14c504de16a81331eb6445c1b0824e807700ec0f8856d034a204401d8027026e07c42b6819703e215b437581f109a23d5c19c4137826e00ec013853705aa0eec0f881db04060f848b383e70b221ac40f8856d25fe20247f983390d7e058413d8ae9250a2ce20b0c1611691080e5a482bf17f1076e2b682b90c1a2e820cbc7c30fbe076a09bc03b03e215b40138137034a065c2b681f106420e9c8ab8b5a826f00ec0f8856d004e04dc0d2c52b0d8a0ce209bc3cd0af207c409b819783e215b41d28320826f0dfc61d40d587b607640fd40a98d9a498a01dc56d004e15e401d80a901aa131c09b852b0b32201c7f487e109fa3d2462341379892323c40a881110c22de43ec8ff30ca24a1435c9289193503560018c99118618e460d40a9807615e42b6802701520e1414a80d5026e14ac2cc880710123fa43f08ff30bd613f45e780e3045e05040af8277042504de19d805717a103561c285791932324c295845117aa038c117814102be2df40c9901720ae3282054c5790ada02a426380d50a56040c2cc88070fc213f455640d5898e15e42b68aaf03da0f64a3a930f1fae175c83486bf100e2f44064866b1fde4e7c09a9031162902a65598103193100ee2bc856d004e00ec0f6813701aa02a42638811032e14ac2cc880710123fa43f087f10fb217ac27e8f4917822da41178651026a4174053848b0d8a4e5a0cbc027026e00ec0f680d5076a065c11790fd238201b485041978152131c2bc856d0b8e10aa054c5790ada000c054852b1e92230c43387df0b3212e431c8c3481ab15e42b68027032e131c06a852b0b32201c4058fe90e7e17ac7a48a7b07ba19e42e08fe715190356013856d032e131c06a419780062b5429588c30c72065a09bc03b03da009c101813682c34a145fd4137a15615e42b68137098e05842958599100e202c7f4873f0ea6179a0b0d0ab14b904de8558a6080770ed42bc856d004e00ec1018137098e4c3c7eb880710163fa43f0876702c214ac27e8f49178208bc87e81350692403c8e041618af24c3c40487d9100e3fa4263856d1fae0ed40b0822f048a43f426791c120ba194485080a700d61ae40e3840f18cd04de101856d00060f4c18282030153000c2b68513199d015e071839c807715e401380a900764c3c403880910163fbc3ec8767006a131c2b68fd7076a15e401385910b7243f41a4860b00ae03563658aa080af131c2b68fd70af23f848618565273e250c5b58057026e1944a428c7120ae3e8405381110916122429b8475034a035401684470eb516e65e190c3150900ee2b6800307a600ec182c52b0d9a4bea01dc56d15aa477401d40a98af2009c054930f100e202c7f78fe90e7e42ac2dc8753060a29742f3c5c114a5)) (q (ReplayFast.packedGroup 6 0xfac19d900906810fae2c38f21011a0da47bf83eb09020d64238941d176912060c1812708eb05640dd447197fe0aec5d3444f857e2baa223cfdf008910ae7f493bf15990cde15d8bd280b708bc8b783e501c605340a9833700b62b8a208ccdb0e563c8459d83ef1efe0da41b78c73061e30f2207cf2107f70fbc7bf436580fe008a1aac4bb244d0d065ae82b917690cee15e8b4b17fe0c3c5e2430396ba0aec5da4241973205cc5a541db857a2bea0a3d2a907e20f245434105875a3bd2060c34f27c900c635783ad006101160228303020a030408bcfc31e7903060228303035a04140228303018226b451881171022276208bc11714723fec43288390ce2193c19d8f3c822f16240ed82410e3e09dc4f686490b5e0b9c42e833a81830c0c0828045018220440a3844f1e7a135c04b811709ae01cc2c4905d014e137c31c856b08e20d0208bc117148226dc7fd885d0281051e2c481db04821c7c18382770d121fac2d785412576025c3148fc6820b20440228303035a01141818147146e27644d68a311ff621847f982bb13da076c0828a38864302740744147a0ba029c1a186650c72051c2b88321109e215c7f487dd06aa0d945228fff13690d962278d7a86ab26bc7ff8a3a828f051c526844f000a1b5485589cc86871c7c0f48e51175216c2082c89902090d062b8844f098a122c3ee885706410cee25a84d70d4618a451443399fa24782190c571250a41544e840e58cfe235c28281350ab603948ad4315a6fe4a12022c81100890ad623986710629050626286290d4501161818045028239c418d89f4828305047388295863627a20a0ce71057e0c6c4e74045808a05020efc6731de9041631c89fe808b0114181831b052a27844da89f5144a194c1d48571250a215442b87a70fba28fc2398105096a122c05381cf03960eec0888a070d5e0d6415a41058dfe28941e59285147e16144278fef038a15c489585251396472c08f8a07061e0c9c1108a170d7e0b2c1f08233068e04d40ef80c901f20ab40c98391020901160228141943a050451b4045808a09165268245144d0116181831b052a27d47d09057015e0c8426b80f101da272c31c806f008a08d4158825d0c221a1a190d057015e3e844e591cb00dd0a5618180c1052a27543288a1f08e612ec33889a907b240fc7db8865019220e44df86a30c52025c26b9438852b102c15f8587079a0a544ed431b86361cb4512431b857a0aec4ea43178ce611cc25d8316861f0f2c0e282cd04410c0e181807d0c16292451a8a3d08e612ec187431781a23eda187ca4913e628f42c183d70cea1f9438d407d861e0c0c3558721146a292451e84bb08e60c0c18783dd20a2277c3288fa1062e44c4117805714861b5485086c500d600140e3904100f90c5e338858313661f947fd430f93be2924182c2bb13e50c0e4088a2314920afc4ef42db8ae2499214fc6c513e1051e3628a46826704cc212411f877647dc08f8146851f3f4491c4205874e485a0a4d35924d50306060820502920a3c2dd80b9148601e450a428f829226cc0608205146a29248ab8a3d02e627cc3389355139242ac3378ad28217042c18b42058292292451180c1057e455c4ef414981820524a36871f040a47042799146840b076c38f820483b71c7c84f4149818220440a489e103b627d415c8a2483b7052451283cd0ad226d40ed8fef1fd24e7c8f0828e83b71ef41a193f5140e091c4e5414982920a7c0ed89d4853f052415f82bd139d05260a48e71135228741ec8587143e0a5623984bb082105262b48fa120ae02bc15f89a113720a543de93f513a2052412380e1046a274c15886c7208640f400342959fd24efc4ed427d9fd6287a13dcf891f3610e471a420f885244e4a184133850e04ca102c68904ee3c92099c61b22a60ac2060c0c1040a1c82060c205146a292c524864d02661aac4f9867301810816099820f1022199413d89d9146e193c1d782bb13da0f7413e884f1132081213ecfe91fde28dc1ee8e71135a09f418d9353141d09ee099881104f612044278fef1fd206b44da939f1ffe0a3e98281350606291213dc20f102219940d6827b051e4a144278fe9057614744d1428f9342273c2c3941d075a18e44e8427ba38204440d683b50c9a15c41ee90fd069209ec942884f1fde3fa413e899f21563f9c4d39265134909f636d86450d321a5c7808f1309ae0d0213dc1ad134226e41ee90ab1fce274c83089d081833c840608f2484ef19cc32c424f88e60c52107c81113c6293410782bb13ed083e1ee8e71136e27349ed8fe714324e645044133841e04cc5138811048b0afc4f14133841e04cc5118a1d10222754942884f1fd220444ea8365135239c40edc2bb13d104ce10781331022050615f89d882670ea41e6896d057e213c42d82bd1fd21d0c9df83f1069209140a081332262076a099c3cd057e0ea44b6884f057a3fa49df885b0e860fc41a481411022274c09989a0828309140a093530995091640889ce841f28dc5128a49041e000c52683a910222784240934f136a0ae473889f4841f29341d483cd10222784240884f10b61d0c15c83f113ea0d247389353136905064f78e7101c605044ef41db841e3d240ed8a14841f290c73889f083b739c44f341338ae20ea49a78396822f51dc52640a98d922112049c03b004e) (q (ReplayFast.packedGroup 6 0x43f402d9131045e027c1bc8fa10682002485081a722ce033c997409f8172016e03a83b700b6020487e83dd013e0de41a4807d1f420d040049167019a2a546168c0b07b2161c328813b0d8e1c6443188670f5a1dd41928827044e0324158866b0162025c04880cfa9121a0a066c6f900ea0edc04083dd1f42027c00483a104c601f41d580d5019a19c406740cd8756415c05380cd028212ec067cc69019e2b320a0c651075605045668aa30b0620544fe88610aaa22220a0c6510756071432283d90b0e218443281fd0e6a27f43ca87d910720b44634828109121a8c239820b041a1b5c313863d045503565628c61019f07142c389fc819b01d41db90fd06921944058c1410c5214e441988371fd21cfc32286f50d8e2a8a04fc081013e19c403a83b724c22cc204fc075076e49845829057014e0edc37c8b2b0ca20eac52f88cb1662071432283d909762184432824f0f2a1f6441c80c9019e0334244814101aa098c14087350416126c16780b08103051c05c808100ea051c1ef83b70cad020603a814702d601f41db926101022d745c88b4b17322db446183d7173e093c064875e810301d41db814707be0fdc1a492610df216ec7d090570682002405783a1050a027c27386470d5a22f4037857301be02048c5806b04ba189415d86f11789051e0a3818f14e5051e0a38b9116960f5418b8b98828f0fb403e8075076e49840b4816b028d05a65ae8b4b16da400c36388630f5a21ca0a3c07d00ea0edc93081f70c8a1b1c43187ad10e60c0a08cc52d0a1501d608c80d7078650b403a8169082a1fac62583c3268a1ca4363870f271a051a0b4ca23189630641a683c30e520ddc363870f03d2051e8c38f8480eb01d41f09057015e0f0ca168fa10e5249d438781e905ae01bc35b86b3047205a203ac0d7066e2dea02dc05b00ea048c08f8385028d016e03a81d900b64c4c1db91e3028d016e03a81d902ee035c02d8c19040e038c89881ff045e45bc64b8573026a054c0a68c4b19221b3405982cd07a619c438e8ae310c64fcc82641d980ea076411b85bb028d08de05c807483b301d40ec822381720dda103c0d717a61ca438b41d981ae288c60c835b26b9051e36a9385000d04660bb8fa700b501d67ef807480cf02341a08fa120ae09641308207046e088c03580670c5e070423380fa80eb01d453989df02324eb406b8b7b27b62baa08cc119169501d618281d9028e01d490a8a5e860b051c03a81d90682192c52f41d9828e063e15d8a86828f01d40ec818f028e49a403e9215259a2c320ecc075028e076496681f683b349a4022418f828e01d40ec830526ae19bc0c7430587ba28149cc8a1483b3051c18282bb178a33f45da416b8ce64fb20a3c07507b60edc37c90ab24d23e8482b807d015e0ef487e83c700de0b5c11c816b03b20ac41cd826f0bfe051a1e3d35716690ef603a90ab07d901d606b8a2315624e0c1e380d71562288c16a83bd01ae0fac1f0916726ae325c39491190d1a01d469f86cf04760c047b743eb81ae0cda1e3c0d71562288c60c83c719fa312a1e3c0d7078e2ac4394867b066e32443388fed1e4a4d540649043208204d428784970d9e0faa1e3cab114464d5c64b42a5878e07ac20140d7854a035c7d38cc8883f09bc8254415877a1c42208c08f09a603d21f9c4bf09610fbe296841e87db0aec57d42cb86b22c12152c0d707860afca168b9084830d741f941f785762f120a3c3a1054a0d1a06bc3e708f6016c0bb80d7028e4d141208c7303ee2b62120c3e708f6016c0bb8147268a035c15f8b6d14e607de39486c7223207dc7d086d510ee3e120a3c0d7028e0afc05c8ad8828f035c05c8a7281af0f9c23d805b03d6035c0a392cd18e5051e1f3847b00b607ac06b82bf2759035e06b83e708f61ca41208ba5187a0ae41de82d517fa0f840a3424181ae0f9c23d805b03d6090415f8b5d048e113a120c1eb057e09020a3d1670d19035e06b83a507ce11ec02d8357079607ac1f887bd1fde051c15f93650005051e83a806116d9035e0a383e1074a0f9c23d805b06ae0f2c0f586f90e520fc43df87a507864a1c88c86b30fd61ab42fb80d705964e6a1f5c3e10cf90e5e8be834686830f0c946868e828f0e941f3847b00b60d5c1e581eb07e21ef47f4814717fa4efc5f8414783a6051c15e8cd084f3118486b41478c32051a134c6c307e104667f58b9880b7011402d90771912332415f8b9080b70114223805b193a327c08c896d109e3fa41348ab1271e50745e98cdf22de325c7a48c4a84d3111c02d8c9f193a011408c864d0ae24e1c77a4119875a0ebc60c90b916f5016e2238045023209a413c8cdb15b215c466f916f00b6335c6398ccb082a3d2213cc27900b62b6c2b883970856213a02dc26700b509e613c8571072e213c7f493bf057e2e6213cc2bf174d09a6134827886770fbc7c04269888e09a42b88397109e3fa49df82bd17e109a615e8bfe8233111c02282690232030c3328ccb08222e9208cc33b0187099c46983bf018602f40e48ae3023204e219dc7270cca332c2278f210b0e0afc1f783ed081e2e9c1b4836f0ae23bd45b68b5d0d2e5062134c447008a09a413ccbfd10220ae45d24269867602f41348587079a03cc07e80c9096a0d041d4864d283a09e45f84341879a2ffc18b8cd286771c9c3328ccb03b6) (ReplayFast.packedGroup 6 0x72c2d08135021e2d6c017852916a2044c03a8349032601fc0d342ed96ae1f2c5ca409f811e04a404f81bd0692119a052c0d924fa0924536856d0c7229941768a71080a3f7c53b830b0d5e362453580a50222023c2a2902514cd101606c824905da29c47ef830b012e0e0609489ab021e072c20c80af02b50c2e12480d90c72299453b801f14dd0bb606c824924fa29b42b6863914ca15d47ef8a7721be12e453741fd879607bc9ec410f825214fc26f8fdd039606fc0de838f015e01fc08740d981b249f40eac1290a7e26ac0e58047015e17440ad82ec81b309242bc83a724fa18e41c081291fbe072c18583cb03fa11fc06c812903963f7c61d840506b201d40ac848f032614940ea41fd849249f41c08fdf0252072c185863903fa15bc2b68d2d18610c2e0538639286e0c2a23fc56f0a210e0693e82490c7207bc0948fdf039650dc053830b861611fc5618381159511fe24092850ca6213c42b8fe90fba1ae423f448195261b142948326861750dc2bc8ad70a52233c43387df0616166223fc8cf15950c2e29e8ac885a715bc185416587864a1c32d816483b71dd4169414f838a050c0ed4075829e01d2125c6450cd6092a23ac08d25490e063298381250911c63e58b8a88cf04d40f344618992130463d42cf995e3fac5f04161859e0582228c5770921113e2bc829f0b310d2e166834b27a9111e30f91be819711cc065434f8a4e0c120edc34f0d92076a21fcb6b17860aec63742fb869e0b3417d40a98a520d3c05444318a6a149c510442b99361a0464c412d825a027a20ac50d1e91103634093dd109d101e64d802f189d022e1b782d504664f5c937808b0046037498c4403974212bc5d143ed87960e9c2bd859b091e0fb48c4880687db0e9c2bd859b0ba60afc00143eb808e47d21b2c065275d0cde0138529066d07f61e581fc806f024c013836506f500d601a86d5006e284a055c75501550f4e26990c486034e9c1809348879f0f740fd43c98c9a35ea1e3d087237d00d62808034863f0d8418f43bd877a1a4c34b8fae877b3ed434e8fb0838f038c1f28ed1038e0ab482190410c36125a017d31d02863fbc403908128ba15442c9802e8717320425e8c92870b320c2648ca086cb4ddc5074085810a0d921bfc67f0ce62b3a1bdc09314650d7e7f58a40866f024c4d841df8c9e0ebc0ef432d87aa3e72192c09314410c5e18b8abd097a2b3a18bc4c109922ae216cc4c115950b3e16782bd057229d2167cab3057629a214fcab309822ab20eec2d9040e29e40ee81ef17560ccc16741dd83ba41dc16741dd85b20b3c14f82cf05b22d041038a790af60f2c1d3831717720adc7f781dd24fa49ec0648baf014e101c25a942115dd0c5e7ef82ce86171a6434f8ef48163056405843058ade1a04264911486071af4a2e42d9a0120b3e31c89e5012649a431c89e5040e29e40f68bab0af60f2c1bf8bb9012616445db82bf28be2d0213bcd251ffd08ae2b681fc841b09dc5ea4207840e08341159009053f0ccc5d5427789822f3a115c20d0456279416c820d040e08ac9348baa8457355c013809313ea27b413b829f0a9a08ac16742d980762eba168ca07007630ba114c5cd278d083611482d10c720b644089313060619fc18282bb04190c162bc8c39185e14a42284303986a0aec5ac42d18c7215e416c8027012627fc2a68a03140215b416842d9a4d208a631c820705b208a44088b5285b318e41038c1b0bd621847f989fb01260b6460e8681018e2d4a16cc639040e27ec7d38092845308a46098c151fee21847f992851fbe3072168c5290b9103d6a168f6b017e0e3405c836d024207849b880f4859f15b424142818ce630d2132c529287d093e33f86ba846f3d24505420b93aa1a0451242078c72081c11b8baf0ada082c2bc832317662ec4294832d119d08de114820b840e18e44f281f101263e9c10542078c72081c11b8229064619fc15c8811041b2d6c5ab85290d8a15b4106423790220ae45ac42078c72081c04989ff046e093c8ab8264840f0a047d380c7040e07c4132c2b913a1081e2bb83c9040e0dfc13242819f4e28041bd8c3684cb0ae45b0424f986200ec50442378af20ea4a0e8a06845714dc29489f0841b12e424141978d8a148a095c56f032d0336066812b019a055c04281bc841707dc5dc420783ee28220fed45d2412201a0fbc56f01b1076e16683cf281647a20ecc6af0de6210442187f11fe614220ddc3d5234d069e93d812908e9043e04281b3021d063e06e9128825f0db4097411d823a05a60b4861d04f505a6218843d087e38aa0a3cf0b1c32065474541419d1239dc0c48df2823b38a4719411b80264b5206bcb1703b62cea06ac3cb03d61032067c3d9062d033686b811b08fd016e8ab805a816306ec046936e80eb0b6408e916080cf0ae457d405b8c72016c59d80d700b63274033805b1676016c61e8a4906b62e941d580d7193a0edc9308c730d8e0f4c16680b117fa099403a8ad919a219fc9d485bb19ad02c64618cd72262111456c4075859a07141c5887280b701d4199805a813f023c2a581c280cf0dc4033405b8c72016a040c35f05aa0c2c31892530c261f3202dc07524d2016a03ec4d32871016e03e808100b62d7404f8b6d11861b1c5cf9131088a29ca04fc07500b60edc9308aea80b701d404083dd076e))))) (q (q (q (ReplayFast.packedGroup 6 0x289a0f9c55708a1071e05f831707a611dc0e382d915a907561e98477038f4d24210806e835f27745238a4505c628ea0bac4dd08bd053e93480088217056c60280228213109c733806903c1036689f8427014b01a4079407b8ab612b202fcfa700a1005e004802f002e18e45039269018e01ea00bc009005e49a406380a5144a275415d89e9005e1404004926900be08bc09a801703fe15840c7942d018e02fc05c845307a6042c7bd80a913810296004942d071a031c9348501005e0db40f08135002e0afc05c810a802f02e400b405f801200bc9348fa7018e091201bcd2d144d00d60f681f1156900c66969357156900764d081ef13a900567d38009803a0054017802700a216443908009148a1aac4f882bb10222772004c01d005e01440fe80090c7200dc01881d5140d00c6004802f0b22007439080150d560ed401a926100a207f401889cc806b00bc0288009003a07f44088035006228640a789e2806f07f44ff8031147100d601889f6803b00d401b80090af600bc0138051003a09dc522856d07b24c3c263880725f23fbc7f486c70db6284c11989c6803b00d4004802f00be007201ac02f004e014401a8277148a455c82b89dd014e19441778a3a806b00bc00a8037001200d485586c522ae18e41a08fa120ae0edc87e83490df2074c0138591260a218c39f80a50a520fbc37a86f3012e1894356809104ba139c2c7821d046a15ac0848192814b01441688d03142d00de01b802f00a2009c4f88a4522ae0aec4ee403781b200bc31c8009038a01448ab803713da27fc51b8a0f10a2276201bc0510c7200dc2b6805126ea029443184c70f5a0b4428b8a1681b300541db802f004e014493089c700bf00541db9261006b00bc02889c3005e00d400440378ada07544fa40358ada014413280a4803b06bc01b4015802a0144017801d006a18e44ff80271a5a28ca00ec05f005e00d431c802700a2007406c8a02803b0024017802700a20e9406c8a3b02ea201c00e89c71fd2092c50941af87b208aa06cc56d0606002202fc009005e00d40138051078200bc01a800900a2017c39b89ec80bf00241ec822b006b00240f78015801200bc0288a1d0ada0c2c0fa80a4801300bc0288035135a002401389b10aea26d498788070fc2131c00a4035801200bc0138051017200d200ac4fd135d002601780510012005402f89ad136a131c31c85e1211203840178051135a15b401389b1066e1ee436282b10cd6120a02fc02f004e071a00ac009005e014400a89b513522044205401580a200bc1178135002a204431c80b900be281c03dc9d1057e27ea02fc02700a2101c08580170d02213c7f482bf046d005e5228a250696000a00ac1ff0ac208bc07183e5005e009c2c88015002e3e8403783650e5249d2004c02f00a200244da89a300a226b4263856d004e26c419b86c501b10026017805106fe164414a83e707be204482e85e123be41440f991c100be037c3bc877b2316424c3a5813500d61c842c884d9085e03c40d7856301720ed41ef802f0c72009c028834100120de436a83a104ba0a1403d845d07e61b1417d843e87e700147108ce11c5d0a560178811052a009c028841507e627c220ac02f017218e4013859108290a560288294882b1ca41bb82110d8a4eea11bc2370615101e50c8a270696291a085c9dd13aa0d2c4e9401584ce0054085405f81be462c02f80fa880b0ae44d143f3857227721bfc639040e269204fc37f013e2a221c5c46107150ee625e84c117c10e067d68f250b2e3eea1bdc689179e42d45ea434f82ae06f2192c6c50a290c669ec900d1c890bd60f7942685a70ea42b7857b05a60bd4835402f902200ba186c6cd08290c2e013832482831b640a041198afa0462176c3e11f810ade2be83f281030ec4040401d83de174a00bc017003909de013837a82d314940b4425b84b60c32132c54d008907f632a8044812707745da403b88f600ea028c1770125007600e805083ab131c05240d98ce6120a017c333005d02a62ba834e814b15ec2948276813f0dfc2da402f805e027c05285290a662de41c08b72814b00bc31c809f16a63f7c5bf8e4510b21f7c1248a690af649f45ba856d0b32131c5be409f815200bc93e8591014a3f7c06c86650e56027c79040d98a5214cc643838118f1029693e8129039602dc05283810ba1029631c824924fa00bc0548fdf01b250cc09481cb014a166c4048ff3250a2ad42038075032601fc0d3836916350366a198aab182632342bd8318815349f40ea8249005e03640548265011e4a1442b87dd109e1ea432986ff24fa18e433281fd0a4a04a40e581bd014e056435c8c47155a305428b8c8e83fb1bfc2c8872b0ca607f2132c0a5012e0994a1a40a981b200bc93e82490c720adc04b80a90702321a054c08f0c7249f40178c130152311409481cb0a9605640de42b79826007c64240d981b20e0406c810fa4fa04a40e580b70ba10366087927d005e03642c88fdf19361994395809f0a5207f62a58fb8821f092493e802f01b215b4052809704ca130c2cc88071fd23f7c55a8fff193503667ef8c8c814b15d42bd8aae813f194c1dc402f814a036493e86391fbe0bb4017856d0c723a0c0f7857b021e1f0c3ef859d0b36130c292809f08e1043e0fe802f8c723a0c1e581ef0af62d8415b8fef0252) (ReplayFast.packedGroup 6 0x297a00ec00905962c5a00bc009024900569bf870480173244004c00b0012031c00b802f002a07c40f7801d003e44c44ee82bf006d007e00e800b002a07bc0f8802f0012063c7b5942d00de3dec4cf401d801600240638017005e00540f8801d025e07d200ec00b0012031c017801503e207bc1f384050039005e004802f001600540f881ef07ce005c4da80c7057e007200ac14f007601440638031006a005437f913101c6007c5bc842b191e32644278fe9102a0e74624401f807601440638639006a00542b7801f0066306c5a981f3182900ce00a803b00a2031c05f8035006207fc2b088c301720f4c019403b805e00c401a9131002e288201ac00b0012031c01d81ed14d2355c547942d074600542b78ab30d02213c42a88591fd21e9c3ef805f155e2ab4227903f0a6a06741c1803480bf005400581ed15661a0442c87df0ade14ac227403b805e002406389a9002a082c1c48a248063053c02f8009007615e4063802f002a1bfc2c8872700622f541bd8b4309a62f2c0978431060900c600486890b221bfc3938f6b040e0eb42b783d7049e0c244308ff30e0e192401884b5070213c4254403187ae0024127830910c23fcc43387df0d12164437f87270af2031c2b78fad0b32078c295803080bf002401d802f002e05d201dc009018e00bc02f8579002a15bc005803b03da2acc2068a6880bf002c4f481ed14f900ee4f489a913aa077c51240358132025a013c24f041900560a780150af2002c2c88727194200bc004942d1aae00d451380c7074630745bf8c950ce2009c62788c3059a326c8988bd70d12379c8704027801600bc05c8034803f14ac00b400b803e14dc054801f00a202fc0a78027031e002c31c859100be00ec05c8727285a114c0558f7b06a22bfa01dc03b0152002c31c810301ee2992081c0a900be002c31c8113020615bc15f8c40822700ec02f80a9001618e45af82d316c1040e054800b0c72009c1f680f7857e2a5a054c14f0016007c31c80510152053c005801f0c72017c60e856f0af2166c4048ff3046e2d4c3408c1a815314ac29a8c1703aa3042005c0a9003e002c1ab83e700a2009c2c8805f0e4e02ac2bc828d0f861f7c07b850103aa071c2ce859f0ade14d455f40f78016007c14687c30fbe1ef47f4802700a20f9c1ab859100be1c9c05580a901ee2b540958adc81ef4efc246812b15a102ae05f818f017250b47b58eed08a63dec953405f80be007a054c01f00160d5c1d292a90f7a3fa42bd926b0d7e40a4335802707960bd406481e7026a0f9c31c85910e520f9c0bb867b1dda40c41bb400b829e002a04cd349266a4e9a01dc237003d002e0058203003d00ce6218c4d01522d8a018c42b16f1002e00f8051004e00c4019800b003e00ec6508c4f156a04ec9aa8671192900ee00f863900a202fc69a81770b221ca41bb82110a6e44642798f7280673e9c019400b8172002a019d1311935002e018801f02ee00ec02880270b221ca429b800b19422ad464d81d5070a07f464a400b817e063c188829702ca44649438d350c0608ec35684f509e60b5c037804f1f1e39640058e6f013200cc05582308063007c02888c300623e9c62740318172007c461852b0c7205dc01d8051004e0a5c2c8872900624464943865d02ca0f0c1a086ad0c0608ec0c780bf1a7e01bc27984f5009e39647a2800b1f1e00cc2f69022806f26d48988a44803f0054017814f0c72007c50481f713f5007e0a78009005e009c01b801f2262031c0d7401f829e00dc0178027003e0e941e693f505260c643de89b70506291a00fc14f001200bc5138a2103aa287c00f8a1a806f00bc2348036804f053c013805101ee164434481031f4e1c9c792812f067d040e344802700a2077407b82070b2215d429588c31f4e1c9c792820d06ae0f3408980b91791009e0ee8103005e27c4013812f01ed08365ea8671179d077610681dd24d20142106c68903ba01442c88fa7018e1c9c79286730cfe093c15c8b9a83bb053c0178009018e0c6a07ac12f01e905d60978a208207005c07bc0f7020615e401789a303ba053c0ba8a7c8207053c31c80f702062a3c15e8a968207040c2bc80f702ea053c0048aad1fee0a7c43387df0b3e14ac29a8aaf03aa2aa20bac3a506ae027c814410381ee00bc0a786d1135103de07b810303ba15ec004814f02ea08340ea8235074a173c1ab87c320521f7c19e85350b3e0ee42648bf2846b00242bd814f02ea08340ea8bcf17960ee429a829917a908360a781dd17a20e941ab833f205105d60ee8243041a3ff2081c0f703ba15ec017814f13d20e942f2827481ef18e407b82350ade040c7f58009029e05d46198c1503aa0cb429a8c2082eb03dc0ba82359fd61bfc0178639029e09f4857823481ef3fac31c8009048a099413b828103aa0a1407b82bd19a90a1661a8c210bd614d4264946081ef002405f8d3502220f542bd83a506ae0af439982f5059e032429a84a50b3e01c407b4281857a333a13bcfeb0c72090c09e828126a909167f5814f0012091413b828503aa093c1c58c7b0c8a14d4a304285829e323a13bc245029e04f4127935484cb3fac01782bd147d09160a7802f04f9075605f81d4840715bc2bc8202846f031c0284235940239141af422b8eea219c8f041fd85ba3fea0faca4513ba0aec4f84035806a)) (q (ReplayFast.packedGroup 6 0x50c36491f909ae116c0ec4221902214041f3804509aa3dac89584f10a8e12a41bf842483cf40246ab8044834b09d4804805b07ce1cac0b0c079027f016c18183a90796071493e8811025249ec0b4832d0cca083474a80a7250a088442b838705ca069209bc01b02ee14041f381370006006416a83510d9218e41bb86d51d6504de00d881107ce0d7409f90571f4202bc0888241079a0034312816114c208cc09b806f06820a7209fc35d0a620e0456e83cd0afe1b1494b86af03c1006e0f3801b0592006c001813f06a205dc36483c30a021b541f3863922260ddc9ce8eb280370f9c391835d02ee0f9c1c180b900061b2400d8f848707140405c86d483cf05dc28083e700b60db4395863901720c0c03c800306ee1abc0f3434f80b60c0a0a4c3cd0291079e3648f850d4e3e0a0d6c13b0d5e06b20f0c63900f106b61d482c503ce06b43df41b18306016c06d872703c205ac3448329018e06c213cc299057a0c120f0c05b0e4e038c1f2805b01b644c4408839d03c209e47b580bf08d50ca6194834e836313640d88fac869f0c5c15e823086530aec15f817485f7205417642b7857607f213cc32d0cca13647d581b1897e131417d40cd8a8603320abcb831962226461040db856e042415e82b70306042415d81e2819b495c73881b121ae055c066827901b61e7c2718023220202141a781c100920dd490e8328856f0adc40880f6856f060c15f829283c720445b94047808e03f2084c18300f701ec26a824901e901ee03d8249008a0d7408482a103c639c41e68bef07062f6a084c07b03c6092402282a11ce219c42c193bf10c621943fa8741057e0adc084881116910ade4088b44821312fc29782b7095a03242ad868522b501ee73882a11796078c5e88bcf00f60f1408441e383c63cf21c5c05b04850e2602d86650e4e0cb479043858afe1b1429881d8870718a4006407b8d8a01ea1c0c3cb045708aca27437f8b864e921bdc37b169a194c5f5437b8c9e19345a342d5827a04fc55241ad8a9e47920c1d1df035a049e02d872081630b540c1812721720eec05841a7811a069a140c36d008a0a7c1ac8d5705010db61ae835b0c7209f21b2c05b0e550d7e0fb81fd057e07c21a5c18b0c9a06ba19bc64f046108fe03f808d047d09ee0c58f3303bd040e21a833680f309ec03c8a97035a040a004c00926e505ae004816a81af002406b40678012019a02dc00900b501160048044807b002401e4337801245da196c00919950c6e0049360863300244ef431780122d2a185c009150d0c2600489f2860b00245ff43038012336a17dc009197d0bd60048bc485df002462b42ed8012312a171c00918e90b760048cb285b3002464b42d38012335a168c00915750b2e0048ab08557002456c429f8012288a14cc009193d0a560048c888527002463f428d80123272142c00916b90a0e0048c2c85030024502427d8012306213dc009187909de0048c3e84eb002452442658012292a127c009145509160048b6c848700245d3423b801229ca11bc009173108d60048b90846300245bd420d80122e92105c0091391081e0048b048407002457d41fd80122baa0fbc009162d07d60048b3c83e7002459541f180122cea0f7c009164507b60048cd283bf002466841dd801231a20e3c009166106be0048be8833b00245fb418b80122ff20bac00917a505a60048cc882cb0024639415b801228f20acc0091599053e0048ada8257002465c4125801232b208ec009194904660048c22822700245ef40f780122e1a03cc00900f2281c0928c3d01ee306c7e19357023903de4088b5f00f2281c1d380f701fe303207bc113023203dc61c41198012377c61e40f781ee2edc4088b5f074e0f6403c8a07024a4bf43ba886704962c1a03cc125023230e40048c3d00f204bc60641198012046461e4125801230f40928a07025630e408cc5890a8604642d6412b801230f40928a07025604be93d812900ea15240578159010a06f2095c125140e20445af8c0d02560f0c620831524fa30ba095c1251fba281a092c009187a07ac60d83b51f8604942d783f5186a16245db8c390f9220846064125801230f40f58c1b07b249a46178fc310222d7c38f8c410672047679e8c388233044c1998c1a82270f9c3918c1b079a040c54b8113187247844338775289e0462089c00902062a5c61e8f3d0a76137c26b8c25186a044c08ccfdf140d044e0048c3d0b12306c0bb835d03d614e47f593110bb23b945db87bd06fa4aa49b483a716bd040e60d8009187a39c45db80f7857220445af407b8ce214b425f807a81cb02f49fe83bf015503160f580ac8157099ca0090268153002464f80ab015214ec64d40a98012327c0548ab51ce22f5c05585250afe1b149ba886310ca32543fa874101c902d63b887f511ad02a66508c950152320c25f80ab0a4a0f6433886c500f502ae0548c830156326c29680ab016901ee2be871d10c621943fa874100f6141205acca1192a19c464d87230d8a3eec79c8fbc8157002464f85891f7d02a60048c9f09ae0aaa01fc6fb0dfa00fa04cc5f52591017e2f4863680a300b42ef818a80771844176403780d2474201ac7f7023232ea019c6511b2500c6094913324f614fc4d583eb018a06f40e580b502b500be08e8169005e09ec21a8f8a805f11047c3401f8012) (q (ReplayFast.packedGroup 6 0xbbc62c80db012e2a6c065871f18b615c4326881116ca0ebc0dc8ef481971aac5de926918a2036c54d817318a501ae62c82bf10222d9201fc06b1da21d9401f8151028500fe3b282c122a611bc31180cb007e106c768832f00d641fc06980cb07260cbc035907a8197032c768800f22a505861e6809a81973b4416087650a3e188c197806b20fe016c0ff907d02da03f407d85b7054e0a8c1d083b52746087400d87270195050e0c980fc827f1b548a1800680cf39c400fc07d003500560fb81eb003d002635783ad0dfe0b7c033817500120d6405c82f5027e0c8c06a8015033904fe39282f506ee1b1ca0740df8e4a3bb4124822280cf060c18581d300120ed493481af0ae24f1417a9261040500261858587075a05d41ac8067061207ac004902880cf03540338811062d03562b8927d035d019e0ba93c505ea019c1b481a681a31b1c17640b187520ebc11840358b1a037c0b3401b869e078400d8165016200d413a834d24d20ed40e6803102220b6a060c3d1038a1ec413181d68163078401a827500360594058818b0182230c89882d281830d3c0f0828d0036059401a8275069a0aac0f581ac8163204410682b9051900d601a80b1066620447ee828d041a0e341c882af0572062a01ac68901a20b4c01a8333051902c611380b10692006c0b280c105a60354186801b02ca04d40a1822f055503560c580d5051a0ae483b820c8183016c06880d50e4e0a340c580b10036059436380c100f20dbc7a0823d00123f62060c34f0036059406082b90ae2083406380b481ab02c41b881f081a3016c1fe828d19be0aac00d817f02c902c606a80d101aa02c4169801b02ca04fc106903503be0f7c3e482aa827f006c0b280b105a603541a7831524d200c206ac13f00b61c9c14686890012035209fc0b105a60a342bf801b02ca1b3493588611fe6030c0b0820c8163006c0b280b10316337c155813f051a05fe061820d247605861a7928524fa02d209fc0b101a30f3c0c540b18162032486b82ab01a2077a058c2970012016c14b868901620aac989828d0e4e035619d81da8163016c8298057051a1c9c19d405780b60bc200dc01b00ae0f6c0fd405780b6015c00d828d0e56035415581eb04ea02c40b040d5851a495c01a82d280af05fc02b80d504e9015e13d8057055605fc03c805b051a1cac09f417f803602c413a805b02fd035600d8a7f00ae0aac1a78079075a0a341e58357003609a406a818a80af016c0ec8057044107661f19051003709ec162827503b2006c14642c586d207c20ecc27b051a0aac02d872703b209d41b1816083b309ec146834f07520aac1a481eb07320b1416981d90f7909ee02d82e483b33fbc026827a82ff0c0c172828d07521cac1b68eed06c205fc00d82ab07324aa416987bd0f7e0c047f78ff307123a4c0ec401ba4ae006c16942e58e422082156c39b223909b6136828305ca0f74156839107ee108c8e585e085cb0ab41c88fdc84db0ab435585a7073e09bc13684d508f215ac26f81ab89ae04ca043c08703550ab62f083dd01c20ab431c83b520a23f743dc42c9830237e2144c2ad083e0ac2141c3dd05120ed482891c106620cac8b382d720960ac212dd0e505920a2435f875324d2096c0c1801f260a21847f98283280e07ca141c285250a0a0a16cc20706b6082a164c05b215607d2144c5e100da0a22161c22922890a2616183670ea61ee4070828885870f84828429d87c247c2144c3e1072d012e0258288836306340c08e7c82ab37ec0bc8e0882a732a43288b8a809740840258ff48197032c2f186910d2a3f12071c1190d5e04aa04dc3a701360fc203ec18300fa204419440b389a60b0a03ec29d02a602cc07181b1102208dc9df88611fe6372c11a807d03f9054e0598183102208c2059c18301c60a74898822f03620afc16c80b3053e054c02b82ec82a70a740c1831511860a540a6cd5704f902ce0aa8153029a0bb418a82950166104214ec18300b60a6415f8811048508ae1158b32848319c43398af68457104c53042218012076e34487271e49076613d8dcb057a06ba0ddc457227d06967868e1b03123a92013c09f03d6009a0bdcea31c3205ec745419f8b0e50720bfc637007a3c620a0c6d9028105a60cf8e9e828305040b4817b032a3a7a0b4ce1502fe37f208bc17318f503d6004926681973f3c7e3869b1f5900c631c8031008a032c05a8c8b02d204d4a408ac7027a03d2065c0b5191601e406581690e3e3334018804506b60e1407ac1171989032e0658ac7016a322c0b48fc30b5e33042c48cc50d562fac0ed81ba819702d40c18c8a816b05a405a8031008a04dc29d8cc4816b05a405a8ac71ce22fac40882b9172502d60b480cb09ae02d46628589006201140f583cd09be4c443de863922aa01e205acca70062011409e944f0a5e02d2065c16922022b1c2d58169079a00c4022858904563312018c0cb006200d4662403182d23b1c26b8b2d011a00c2065c333191500d609b80cb04ea011426a8fa701ea00d44da40cb834a032c12482aa819706941f3854904923f7c93e88110c7249ec5678add22562b1c53a8079014e12d406541a5826e3f7c01ac1a503b22934804807907ce04bc2a480032256050c36487ff19aa135c01a87ae83b306942c081d307ce079c03c8359044204bc2a480032256) (ReplayFast.packedGroup 6 0x3fcc0c58111039a072c7d0838f1ef602bc05b8b950216436c09784031a062d9a0c5c3a510fe0bdc5b3820925050616302842882ff0a7c00d82bf063105d67078ee503123a62042c32d276d01d60ba81b300ea021405781ca82eb05d4804837482eb06cc8e04077885e01da0b9c42f0c55013621c804c82e310ec0264167886e01320b2c4350099055e219804c82ab110c02641538882013207bc43d0099032e06580f682a306c40aa414989aa464208bc1170349040e2b883c880fb00b4081407b80f601f204cc61701310426084807c828744fca32802e827f0aec15f8bd0827319c40e34137817e0112095d269008904960a58170824704e4158411d838605c4022411997f204dc5ea40a3843a11e405180f2822f045c0cd81851c09045e75f81811c79044e314804c81ef3ddc34c8f6881c7028c07c409b88ca026a06fc09f027a0cfa017c02f08de013206dc2410455033675b86991d7d032e35086971ed9030678086a11e2502d634f847d0061026e12a8636801300241824097817e03f2035c539009b01ac934804d01b62aa404b806b013631f49ab927d1435026e026806b093a0a4a035c09b009a01ac640409b80d620445c48183157a0524653406b81360474026829303060b4404b80b501360134149806b242a07ba05ac11302e60492035c09b02320134149818305a2025c08e80cb016a213c02d812b075a033412d83dd211201ac1a482cd01820ccc12740cd809a0a4c7f4818305a20b9c08940cb8c9a059a05ac09b2516059a04dc09b019618e405a80cd250a4fc44088b54816b215c3ee884f019602d482e80a70306026c06f85711af62ae47f48fef016a060c04b8fff273e4c1409a86bf02a1037e7f480b503062adc7fd8ca2819702d40c180cb157e32a440881491715033631c928b183d02d605a804d18f2032c641809b1022199463d804d10222dcc94288570fba213c06d8aa9038a03342b88585097611cc1e492270fda3c04053840909b616a40e581cf077604c427b910304fd036e0268142819b013406640cb816a013438f80cb019b050c04b40cb809a02d438f8c7901962f2c0a181171551032e05a804d0e3e31e42b481651551026e05a809b0e3e013463c865103c5026e408809a81731a7478c40b5902202d493a80db012e01347928671067a1aac63d40b581b6025c40886651e42026e0a9864d0c9e2e02026c09b057e01340f38811013602e45aa83a5205a2e0a026c0b501360afc0268fa71022026c06d8a6b02ca2e0205ac3e70e46204405a901b01360f3405c835d07e21ef43df8fe91fe640fc31c8156816b204404d80b91f4e07a493a86871e4a1a5c78c409b809a032c26a80b5019a2af407180cd157a013406584d5016a02e404d80df0089026e0668abd009a032c657858309aa02d405c812319760ea404d82a501ed048e0668abd009a032c26a80e30169033609f804d01720f9c7389257067a1a2403580cd145a0d44774812306ed033602683e7019904fe02680cb09aa02e40ba8abd02fe0114860813e82ff04dc65a4175996a013406584d5016a02e40718cbb01364ddc07bc2cf171201ac9b48b2481c7059402640df9976026c83b8b88819701340658cbb01be28b409b928e81bf01347638cb5017204fc69686a500f1032e02683e70dfe3dd41d486ff017201341f38a2d0e46032c93b8cb48173025c0ba80b8809b006c02682bd0226030c15f80f6809b037c02d812b049e0ea4168804d10560b72026c05b02560ea412782d101fe01ac04b83cd07ce0a041f887bd009a044c7f5812481bf016c05c83e70c72092480580de8173025c07180b900d5038e04b83e701c605fc408818b057220fc4eb418b9ce220fc4f5417f81c605fc04b8e711022062c5f182b91715062e1d286c706a60f3435788bf1e86153c1938191241d038e36383530622025c1f38725049218e41bb80e3281d05fe04b8639102239c45d682b916a905d606d805b102215a45c482b917c105960a481d3012e069c0ba817f05be05920bfc14902fd05d60ba817f902218e45aa417583a6025c29d84df0b124c443de85dd03c505964088b7316aa34b45c24149829205d4430923900d60594149816d857e006a0b2d0ab03dd05260ba81d3012e1dbc9cf813510c2161c1ec86390292059419c923901361c6403586bf004a31f41da9261164105963df876f03a6025c61393f502da3ccc658414982ca05220bac47b03a6025c7f9928502fe3fbc3ba87bd10ce062c31c8fdf008a06749ab817518f63fec640417580b6074c04b871f02ea377c7f58caa834f1c7c6ef8a91027d06760e98097074e402c954419389be0bfa0c5c12b03a6025c0e28639184e4fd4641816d076a0bac0359261164d05fe7f9928502fe32ec0bf814983a6025c9cf81350b0e016c31c8fdf00f228b41ad83ab21d232d42c4853b004a0c1c35f8149190105fe7f9928502ce3fcc94282bf08f60aec0e98097273e04d42b280c902da3f7c022935726ca01ac1e190572226064c0ba8c7d179600941f08239051105d6136871f1bbe2f720b6cbe304da320a0b3c05b025505960e98097273e04d41ec8ffb260a478435f812502a30094655409b879a026c1a492850572081415f884f00d64d4c5f0414381b63202069c5610b59032e2bf86c506ba0522035c0cb00d6310a065d26918a2)))) (q (q (ReplayFast.packedGroup 6 0x15402d80790e921d1c849868b045a16cc307870d08aa08540028f971f720b7c892819b05663f4a016c00b069200b409386ab015500761a4805b0bde007401681091a1e02ac82786431cd500b609c801a803b17bc02d802d209e19843218e6b003900b602d802d22da0182016cf9f27f900762ac80608017002c00e8259005a0a2c07e921d01e500b6005805b06fe199400e805f017e02ca00ec00b003a00b406380d4805b016c10f8d570cc9007600585ef00b60054332837f022a18ca00ac05b1a1e09ac10c400b8016096400a914d03fa006c15d90890405005600582590c6e0d9400e8015025a0a0200ac259003e3bb47bf8e251e623d4c00a8055022500761b2805b03ea081c00e93cd1b29002e00580c70016355c00585f509d63cd41128049010e02ec269805b208a129a005c05b05e201ec312805b065a0d94042814f1ec2392c1fd836d01520a541188571250a215c3ee88390016006c1aa84bb005a433c351407b8036016c139805706ca01ec07a81f703ea193420740f580ae4914139807b06ca006c00f805b00c2005c07285710c9a00247b082bd05360b2c082827c81ab016c13891d481a3424412e4061802e03441d48061003e016c00d872701fe0ca4344816b01ae0af418580d51dea192434e834b28e603d410b825306363e0207fc0d100360afc030801f01fe030c11d40ff81a2006c15f8061002e03fc061823681ff0ea47fd88611fe625b493d80c3017e08d2068c061102249f40984061803e0184165829f05da20440688131088a0532055c05b0e4e0d7c1df80bd018e04240558f8080c303fc00d82bf02c6219c3ba8811003e0c6411d8061048903fe005815b002e0ea400f80fe829f016c332832d1efd04c600b801f05da0b2c14a828f0461005e02d801f029e02a40f68017201209940f58131003606840e8413180b602a40f68017003e053c804826503d63fac182824703e9005e02d801f029e02a400b81eb04ca006c15f8243018609e200bc05b04ee04c40f680a902d2006c00b902a82d3016c0f6801f029e05a402d80a902ee0994061816d071505de02d82770262007c0a780a902ee0d5c27691eb015905a67f58304808f0104023416380364efc17d404984b2097c024855e82c305840cd819882c301c40ba818702d105760aa804d1f2505660c88e3e807b00f4899412f8c6e00cc823403d825e00f402d815d0a7e1c94819828306ce45d40e08229047d00f60ac836906ce0d8c6ef805b058608a401e80f506be099c14e842882b3057429f8163038103fe00581dd01fe056209fc2d70395042605e83bf0402094417081c8811b0d5c1424075811a01d2033c06702122bf2098c3a5075a0a62090c637006618ba03cc02b00ed00ce31680330b864672019c62d22a600cc31685c30bd100ce03c8033243a095c079862d017e1362089c02b25720b1a067c5a9024d032635781e480f317cc2f8862d0b86408421240338c5a170c10740039022000c067807920ba060c0538343019218e401940c9972e2e3c5388ba31eaa040a019c00300f2060c06788110cca044c06490ab0daa00cc2578005057612da089c26d00f100ce663803318e1032652e8b2916062ce457c83ab033d01e603c8121155e0f6400180cf190e032403c8121155e161c1ec8003019e321c4088b790ca2323c33884bb026203ec38d8865162a20e404881130d4504c6001807910222de415d81ab17a10486001807910222de4033813e8193032415a8c8e819f135405f80fd00f23e9c93480a91aae3dac0018811225614940da81b080f30f9c03c84d51f4e1c8c89591c309c101e600182bf0006033c022807910222e5c9df88611fe6372c7ef8ba2819f01e40018811057e2e5c0678a71057a0422067d3bf10d21d0c4338775019e07ac030831d16922dac24c8b5a80f3000c4088212800720445d081b30c72048466c8131193201e40018ad480f3019c0d64003993201e45d083ab03d60c7407f82b90f7a000c5fc8b371fd2092a098c71f1f8605ea090c121017e00c40d9863900f20d6c4088ba1250a05844278c991fd209b424341218c7201e40d9905d039e072c64c838d0722048409881b915aa06bc0f581b7063906e62c582f882c302fc01882b902c22fe40f5806715a906ce40881e7148a2e8403c81b319b204bc93e8249066631bc0188ad5061e32620d9cfdf148906c65bc8c171442236c58a80b3022506be4088ba1035b0ae45fc40618b0a01820d3d0570cc9063658c81eb14c105ee72885b082cf05ec71d8e2d02ce39020bdc17b1f1a05547c8417b82e201347d7417982f6069c0c681791c05069e1648e7a8317385c0c58e14824b03ac09241a58652006a0d0c14f02760b8a0ced269017a16fa03dc07b052901f634f807c8323390c0b38e308317059c708410b800e0ba437386e51e11024e050810a80130024049410b892611e205bc68b103a05ca045d13f050e03ea03dc8110116011403d80308117022c5a382bd0061022e11a818b0062019c536808b02ee1b1c98280b710c1022e1a9835916ce2d5c0458ae680f70af41f3807b14da07ac5a3835d259a2d9c085886710d21dd43a18565273e4aa4064813515ce0c7c0d040b7846a01141f381e716ae0af45738b4700f629b405b9133171e340c0c5c12f16cd042e9df8b8c816f1ab404682350f4a) (q (ReplayFast.packedGroup 6 0x28c00280628003000490680e7240d002600d800880831134020804b012900ce019802b0daa065c703404b811a00141998fdf015500f60438074806b001404b402b85aa31bc09d8ad4804b3ae40ab8ec48037001400d80b2802700ac163877f00f100460569464801700140524009800a018c051808a800b002c002807b0102004c8ff800901b2230402f805b003600441de4013800a03cc002807b0102002406c85cb0baa0322008c06b0059002e00880050102002a008c01100130014040800880230044002808100360362008c0110102454a008c08100260094016803501de004201ac07b0b96001407985d50102032406c4025800a02040124013800a02040098025821e0362009c059000a004c09f80ef00f6016c2e18005010200940b3881120ae01fa012c0ef00f6020420e90950236097403340138562001404080d90b86187c01a8bf301522f5401685cb00f60204051804b09be0094356813500e615ac1ae847900260cd408883cd0b064a5c23186c71512026c5e34035805a0204035401180d639a2002c081000a028ca32800500c2026400880f1010205640ae8fb302e23e3a002c081007a024c2e580051e56387c0128424800b001404985cb0b8a01ec7e680f100ae028400880ed010207e48a9842500da0ac47f28035208e059c026806f00ba0112037c0f1022e1a4c0548026807b00f402cc0810c2a048201ec08f01a6159c07880ed010200f40168059019e01bc79584cd22a63cfc099887b09d205e405c80a9023101be02c80cf007a00b4069856701e23cac274815080b300f4016808f01a6004407880ed0102059c03784df1cce3cfc09980a7022e1a4c0548027009900f60698081011a0ccc01e8e6700b900f604080f100f6146c01e81c100b2086c1ba408f9022020403d808f00de394433240d381020bfa008c08100f60c4c2e280930022032605181928167021c045409b87c6057c0a2408f811e033c064809b00e613a405940c9843a038c8f940b390223e84332408f811e02cc067806100b6015c17f84250a320612059c0f11022069a026c18b009a05540b880b2809b3c240268ef2818f028c031408f814a00440a1405f8146017a03fc37b1801016602c805d8252017202cc07f00b206a48a98e6704ba146c84a84f880ff01fc047805f0146109a002c0d30009012e0258004818b09b400240c38292001205fd1c7000902f68c0800481770a8400240b3882e0012012c0250009003e0078004816344b400240ada4ee0012055d12b000902a67e18004814f456c00240a59e7a0012051c5890009026e2d280048133168c002408d8a920012043c547000902162a080048103135c002407b89aa001203ac5b1000901be2d6800480c716ac00240618b4e001202fc05f01e249ea02fc503000901760df80750379016e3f5915704e1015e32080a2809306ec01bc03701f5000e0018004807746fc76882b08067393434c8e36805b001402284d51f4e49a48958005008a3dac26a80bf01fa03e402e84f1094611dc229401f9d76066c750401d80c6474200dc53b0009005e0ba81611bfd001640880048017186c004c42900c60292002c05b000a0ff400b40058012001400581f7285a3dac00b818f1ef601ba004c00b0036016c1969269066e02a2002c05b0cca002c002801b003e02a416582950e4e02c42b880091f89005e0d2801700360aec00e8056802f0c5c02d8243001608c493482350ae218e414286af00bd002e1f380170036007c030835f06520afc119823b03d6091c046800a802f204400b801502fd005e408801500360d7c1948015000a11d40304015a4d20ccc02240098d2e3bd2002c005002a0182002c0050012093402b40158012001411980172156002602d8721000a185c8ea8099005a199c0028617002a00b404c81211f464754019801b056e002404083b107ea3772004c05b06f20a0c004403380364e241fc82d9029e3dfc269869f1ee100b6002861701ae18c4128835e802b001400a802d050608cc061835e805b00545068017800a026400d802d065100560938061000a39243558ddc800b001401d8015002e18dc02b809b08da100415484fe802b005c01d85f500c2005486e8032807700b400a4033a7f6035a016c05b077e02f406385be802f001412a809104ae0054097802d0f1e086200ac005002a005c12b802d80b61c841ff8060802f001422c8636802b016c3908015002e00140198257012218bc097803a802f20841af401590420692005c0170162007c11880ad0475001600d805b0016001400a801d076a00b4129819d00920aec1c54049a4d2006c024857100f50126934801b009201ee15d823480930dac024805fa4d2016c196870110ae1f7400d905d014e0aec08182368093006c35782bb050900b693483490036016c0fa81f301aa19342b8863900b607d4312801b040e4f3435780c91e3a391c0cd82b720ee082a00ec05b04060dac0044015800a0694005802d0bde0efc05e801d002900b61df80bd0522007615481c8800b002c02d801d005a094c002947325a603941d98060800b006c02d80050716012415f80a88093049c3554005805a002c00281270692012418c8e4906d20182024c6ab003e08ec05880c504610016005802d04a600cc00e801b0c9e049c7908f4b1c963d8414b91a50056) (ReplayFast.packedGroup 5 0xcfa017c04b0c720df2015c05f000a03ec19080fc80470024002800f00460014038862101f500a608f8376804700ac014800500e203f407d809d0002017c004804b007200bc4168069093e029401180e9008a03140be906d006205840688372807300ac014800500e203f407d809d00be0024042806901d241b401c83e1068e0e6c1e34039800a01c407d800100d20024042906d000e00ac192811f01a100c61f0855c805700140528ed0805301c40008009010e004a012c00501fa004c004808501f6027402f92ed0296012402f804b00320f8400fd0bd055d004e0028009001e001405f807501f603f404e805f25da052c0258019050613ec385872280030024002801b006203ec07e801f1c2a000402980551d3e3b740a5803f1da2075408e4001800a007c00d803900623854785807d1de203f407d809d00be002402580131da60294012814b00ca4bb400c816f1d120a5c18883e10052000411980770eb23b72012c0310036012c01281410059009600f801b1d3e001401c80311c2a3c2c03e8ef1008e1804052869f01fa012c09b800501fa03ec04e805f02c2040417e806923a2089407493fb0055007e0128031007a010c0c480391d4601f474d869f0036001407e80fb013a017c0048069089603a400f82970bb6013476891bf1d2e180c05b90a88087001401880fd007a006c0128141008600e407d809d00be38646fe869f00d203a40118107018e01a402f91bf20da16540154025804a00c400d800501f601940048041818e4952012c031000a00f400d806101fa03ec0a5814700820654025805f004a001c004844b0dc6385a020c005006203ec07e809d00be4bb400d803f00ca052c01c80bd017e00240258d2b1be63a0403e80551d0a004c0238e7f00461804052801900ba018c927800127f60d841124039800a00c407e80fb00363bf4709803d0312065474e814b1d0d00c6002801b017a002404180311ab2116477f805907d100c600280090122116402b8b330072002404880830082001400d80bd0942019c22c8057006212ac44b800f0039019e73080b51cbd00e600280eb0012019c226803880cf03ac8ff800500ae006c058803080af015c0604063872a0f84a1d4061800a03ec09280fc80bf02ec004405d821a05ba028d057078602bc179403d800a03f40258136804b14848a040118022001475c4011804a00f425a8010804b00f40128eb51d8a054c07b8e091d8613bc1a28ecd0dba3b3a01ec4b50079009625a807500a212d422b91ff00490146704816500be021422a8e091d8a014402e405f896a01d202eced11d5d016624a906c80af1a7434f8efe809b))) (q (ReplayFast.packedGroup 4 0x13d438980aa802f001400380fb01c2047a009c005000e03f407d814b001a0f84197801e801b012c00680c5000a001c07d80e1002e00a400940178096047c1084013809600b4003800908aa00460308016801b0014004800f00be012c00c802d000a001c000800d00660604008400d80960314002800701f60384391802922ae012c01680c5000a001c07d80e10002017c08f834104220984065818c800f001c0048083001a10b40448050800f001c004800508ae02aa006c0050012115c06340078012020c2f04001800200340058006800300040058023000a03ec3108e16801b002c00140018016008c00280030002384c003d1d70019000e002801d006d00060058ed10c4a000c011800100120014158806901ba111c0038021008e112422681231c2a004c706817d1bfa00c406891ce8043002c76880030562111c003803b0c061a840118001001200347068e110bbe05cc40e868b004a00846fe400d8006002c76882b100760004004845701d6030c02d40038012003422c8009001a024400180830016115c836810a801b001407d80690055000e01786890096002c09583490046017c00280391e06000c5308a5d14a20f5c350800c800700bc025800b025600f409e8002807b017c011800b069200bc025812b26aa00e606d809f0346) (q (ReplayFast.packedGroup 3 0x1400380fb00be002c07e809d25da00240008015001a000400a800907ce001400380fb01fa027402f800b01d2013c97692d1001e037c19f8531010e03348bd8eaa8003012c0168005000e03ec07e809d00be002c97680010012009c006c087022d002e0048087000a001c07d80e10016047c008400b80160034002800701f6012c1568061006a0112008c00500160034062800701fa012c2ac89bd002204da005c00d018a001400380fb01c203f4004804b0036005c1be823327fa1564137801301a217bc331800b093e4952009c013001a0314025801706fa15641c8801b000a001c07d80e1001200b40a08041000a) (ReplayFast.packedGroup 0 0x90002001400780028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35591 : (runProg 6 (evenMask 217) (s35591,get4 s35591 0) p35591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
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
  intro h8 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5582 u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6772,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4078,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1120,Z5226,Z1120,Z1120⟩,⟨Z1940,(R Z5713 u120 120),Z1940,Z1940⟩,⟨Z2810,(R Z7189 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),Z4375,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z5341 u20 20),Z1349,Z1349⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7463 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z570,(R Z4606 u120 120),Z570,Z570⟩,⟨(R u29 Z1471 29),Z5464,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),Z6424,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R Z7729 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5006,Z932,Z932⟩,⟨(R u99 Z1800 99),(R Z5609 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2616 113),Z6804,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4203,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5252,Z1167,Z1167⟩,⟨(R Z1971 u110 110),(R Z5748 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u24 Z2859 24),(R Z7301 u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4422,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1382,(R Z5376 u20 20),Z1382,Z1382⟩,⟨(R u99 Z2235 99),Z6148,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7482 u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z588,Z4922,Z588,Z588⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5495 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2461 u64 64),(R Z6532 u64 64),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3555,Z7803,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5034 u103 103),Z986,Z986⟩,⟨Z1837,(R Z5648 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4262 u20 20),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z5277 u103 103),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2038,(R (R Z5792 u103 103) u120 120),Z2038,Z2038⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7381,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z524,(R Z4482 u103 103),Z524,Z524⟩,⟨Z1409,Z5418,Z1409,Z1409⟩,⟨Z2273,Z6252,Z2273,Z2273⟩,⟨Z3335,(R Z7545 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z616 u80 80),(R Z4942 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5524 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6628 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,Z7834,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R (R Z5204 u20 20) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,Z5675,Z1858,Z1858⟩,⟨(R Z2782 u120 120),(R Z7077 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4330,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,(R Z5315 u20 20),Z1309,Z1309⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5964,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3056 60),(R Z7421 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z551,Z4534,Z551,Z551⟩,⟨Z1441,Z5441,Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R Z6336 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R Z7626 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4962 u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5547 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z6688 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z4989,Z883,Z883⟩,⟨Z1712,(R Z5590 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z6778 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4090 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1139,(R Z5231 u120 120),Z1139,Z1139⟩,⟨Z1947,Z5720,Z1947,Z1947⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7195 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4387,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5353 u20 20),Z1354,Z1354⟩,⟨Z2212,Z6080,Z2212,Z2212⟩,⟨(R Z3183 u61 61),(R Z7468 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z574,(R Z4627 u103 103),Z574,Z574⟩,⟨(R u29 Z1478 29),(R Z5469 u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z5012,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5617 u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u60 Z2645 60),Z6841,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4215,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1192,Z5258,Z1192,Z1192⟩,⟨(R Z1976 u110 110),Z5759,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2928 113),Z7312,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4435,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1388,(R Z5384 u20 20),Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6172,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7488 u64 64) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4926,Z594,Z594⟩,⟨(R u29 Z1504 29),(R Z5504 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2478,Z6548,Z2478,Z2478⟩,⟨Z3572,Z7810,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R Z5047 u120 120),Z1019,Z1019⟩,⟨(R u99 Z1846 99),Z5657,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2734,Z6876,Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4291 u20 20),Z300,Z300⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5283,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2047,(R Z5807 u120 120),Z2047,Z2047⟩,⟨(R u60 Z3009 60),Z7390,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z536,Z4494,Z536,Z536⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R u106 Z2281 106),Z6276,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3352,Z7559,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4947 u20 20),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z5530,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R Z7841 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3886,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1076 93),Z5211,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R Z5682 u103 103),Z1862,Z1862⟩,⟨(R Z2786 u120 120),Z7100,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,(R Z5321 u20 20),Z1321,Z1321⟩,⟨(R u106 Z2166 106),Z5988,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3066 60),(R Z7440 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z557,Z4547,Z557,Z557⟩,⟨Z1447,(R Z5446 u103 103),Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z7706,Z3437,Z3437⟩⟩,⟨⟨(R Z776 u77 77),Z4968,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u24 Z1611 24),Z5554,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2530 49),(R Z6700 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),(R Z4994 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,Z5598,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6783 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4103,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1144 u88 88),Z5237,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1951,(R Z5727 u103 103),Z1951,Z1951⟩,⟨Z2843,Z7241,Z2843,Z2843⟩⟩,⟨⟨Z459,Z4402,Z459,Z459⟩,⟨Z1360,(R Z5361 u20 20),Z1360,Z1360⟩,⟨(R u99 Z2220 99),Z6096,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z3208 u110 110),(R (R Z7473 u64 64) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z578,Z4675,Z578,Z578⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6504,Z2435,Z2435⟩,⟨Z3505,Z7754,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,(R Z5021 u103 103),Z962,Z962⟩,⟨Z1829,Z5623,Z1829,Z1829⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6847 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4231,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1197 u88 88),Z5263,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2002 u35 35),(R Z5766 u103 103),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u60 Z2961 60),Z7346,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4450,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1395,(R (R Z5392 u20 20) u103 103),Z1395,Z1395⟩,⟨(R u60 Z2252 60),Z6204,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R Z7521 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z601,Z4931,Z601,Z601⟩,⟨(R u93 Z1527 93),(R Z5513 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6564,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3589,Z7819,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,(R Z5194 u20 20),Z1029,Z1029⟩,⟨(R u99 Z1850 99),Z5663,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2750,(R Z6938 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z320,(R Z4307 u20 20),Z320,Z320⟩,⟨(R u29 Z1261 29),(R Z5290 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,(R (R Z5828 u103 103) u120 120),Z2067,Z2067⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7403 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z542,(R Z4499 u120 120),Z542,Z542⟩,⟨Z1419,Z5431,Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R Z6292 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4953,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z4059 u20 20),Z141,Z141⟩,⟨Z1091,Z5216,Z1091,Z1091⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u63 Z2795 63),Z7165,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u72 Z392 72),Z4350,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1328,(R Z5328 u20 20),Z1328,Z1328⟩,⟨(R u106 Z2177 106),Z6008,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7446 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z561,Z4567,Z561,Z561⟩,⟨Z1456,Z5452,Z1456,Z1456⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z7711 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z796,Z4973,Z796,Z796⟩,⟨(R Z1629 u64 64),(R Z5561 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),Z6748,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5000,Z923,Z923⟩,⟨(R u106 Z1753 106),Z5603,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2612 113),(R Z6788 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),Z5247,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,(R Z5739 u120 120),Z1962,Z1962⟩,⟨(R u24 Z2850 24),(R Z7296 u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4407 u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1370,(R (R Z5369 u20 20) u120 120),Z1370,Z1370⟩,⟨(R u99 Z2229 99),Z6120,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7478 u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z582,Z4703,Z582,Z582⟩,⟨(R u93 Z1492 93),(R Z5483 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6520,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3545,(R Z7767 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,Z5027,Z979,Z979⟩,⟨Z1833,(R Z5639 u120 120),Z1833,Z1833⟩,⟨(R (R Z2680 u120 120) u124 124),Z6863,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4246,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u24 Z1203 24),(R Z5269 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨Z2990,(R Z7376 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z517,Z4462,Z517,Z517⟩,⟨Z1404,(R Z5406 u20 20),Z1404,Z1404⟩,⟨(R u60 Z2262 60),(R Z6232 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3327,Z7541,Z3327,Z3327⟩⟩,⟨⟨Z611,(R Z4937 u20 20),Z611,Z611⟩,⟨(R u93 Z1531 93),Z5519,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6612,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3596,(R Z7826 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),(R Z5199 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1854 99),(R Z5668 u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2757,(R Z7021 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R Z325 u8 8),Z4321,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5303 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5858 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7410 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z546,Z4515,Z546,Z546⟩,⟨(R u60 Z1426 60),(R Z5435 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2305 45),(R Z6320 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨Z746,Z4957,Z746,Z746⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5542,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z6676,Z2522,Z2522⟩,⟨Z3672,(R Z7851 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4067,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1102,Z5222,Z1102,Z1102⟩,⟨(R (R Z1920 u97 97) u103 103),Z5708,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u63 Z2802 63),Z7181,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4362,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1337,(R Z5334 u20 20),Z1337,Z1337⟩,⟨(R (R u106 Z2184 106) u110 110),Z6024,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7451 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z566,(R Z4589 u103 103),Z566,Z566⟩,⟨(R Z1463 u124 124),Z5458,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6400 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3470,(R Z7722 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5573 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6774,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z174 72),Z4079,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1128,(R Z5227 u103 103),Z1128,Z1128⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7191 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4377,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,(R Z5346 u20 20),Z1350,Z1350⟩,⟨Z2199,Z6060,Z2199,Z2199⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z571,(R Z4607 u120 120),Z571,Z571⟩,⟨(R u29 Z1473 29),(R Z5465 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6428,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3493,(R Z7731 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3799,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z933,Z5007,Z933,Z933⟩,⟨(R u99 Z1811 99),Z5612,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6832,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z5253,Z1186,Z1186⟩,⟨(R Z1972 u110 110),(R Z5753 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2861 u64 64),(R Z7302 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4427,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,(R Z5377 u20 20),Z1383,Z1383⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7484 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z590,Z4923,Z590,Z590⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨Z2466,Z6540,Z2466,Z2466⟩,⟨Z3563,Z7806,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5042,Z988,Z988⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z6873 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4266 u20 20),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5279,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2041,(R Z5794 u103 103),Z2041,Z2041⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7382 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z531,Z4489,Z531,Z531⟩,⟨Z1410,Z5420,Z1410,Z1410⟩,⟨Z2275,Z6256,Z2275,Z2275⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨(R Z617 u80 80),(R Z4943 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5526,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7835,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3883,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1042,Z5208,Z1042,Z1042⟩,⟨Z1859,(R Z5676 u120 120),Z1859,Z1859⟩,⟨(R Z2783 u120 120),(R Z7078 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4331,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1311,(R Z5316 u20 20),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z5968,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R Z7434 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z554,Z4535,Z554,Z554⟩,⟨Z1442,Z5443,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R Z6344 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,Z7630,Z3422,Z3422⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4964,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5549,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6692,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z900,Z4991,Z900,Z900⟩,⟨Z1731,Z5593,Z1731,Z1731⟩,⟨(R u49 Z2586 49),(R Z6779 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z181,(R Z4091 u103 103),Z181,Z181⟩,⟨Z1140,Z5233,Z1140,Z1140⟩,⟨Z1948,(R Z5721 u120 120),Z1948,Z1948⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7197 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5357 u20 20),Z1355,Z1355⟩,⟨(R Z2214 u35 35),Z6084,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3195,(R Z7469 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z575,(R Z4631 u103 103),Z575,Z575⟩,⟨(R (R u29 Z1483 29) u61 61),Z5471,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),Z6444,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z5016,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5619,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2651 u20 20),Z6842,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4218,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨Z1987,(R Z5762 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2933 113),Z7325,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R Z4438 u103 103),Z499,Z499⟩,⟨Z1390,(R Z5385 u20 20),Z1390,Z1390⟩,⟨Z2249,(R Z6176 u80 80),Z2249,Z2249⟩,⟨(R (R Z3316 u120 120) u124 124),Z7493,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z595,Z4927,Z595,Z595⟩,⟨(R u29 Z1505 29),Z5510,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6552,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3574,(R Z7811 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨(R u99 Z1847 99),Z5658,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2742,(R Z6877 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z314,(R Z4293 u20 20),Z314,Z314⟩,⟨Z1254,(R Z5286 u103 103),Z1254,Z1254⟩,⟨(R Z2053 u8 8),Z5809,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u63 Z3011 63),(R Z7394 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z537,Z4495,Z537,Z537⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R u106 Z2283 106),Z6280,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3353,(R Z7560 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R Z4948 u20 20) u120 120),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z5532,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R Z7842 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5212,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R (R Z5683 u103 103) u120 120),Z1863,Z1863⟩,⟨Z2787,Z7153,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),(R Z4339 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1322,(R Z5322 u20 20),Z1322,Z1322⟩,⟨(R u106 Z2170 106),Z5992,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3067 60),(R Z7442 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z558,Z4555,Z558,Z558⟩,⟨Z1450,Z5448,Z1450,Z1450⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6372,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3439,Z7707,Z3439,Z3439⟩⟩,⟨⟨Z783,Z4969,Z783,Z783⟩,⟨Z1618,(R Z5555 u120 120),Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4996,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1736 u42 42),Z5599,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2603 113),(R Z6785 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,(R Z4107 u120 120),Z187,Z187⟩,⟨(R Z1145 u88 88),Z5238,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1954,(R (R Z5728 u103 103) u120 120),Z1954,Z1954⟩,⟨(R u24 Z2844 24),Z7285,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z473,Z4403,Z473,Z473⟩,⟨Z1363,(R Z5363 u20 20),Z1363,Z1363⟩,⟨(R u99 Z2223 99),(R Z6100 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3209 u110 110),(R Z7474 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z579,(R Z4679 u120 120),Z579,Z579⟩,⟨(R u93 Z1488 93),(R Z5477 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2446,Z6508,Z2446,Z2446⟩,⟨Z3506,(R Z7758 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z5023,Z967,Z967⟩,⟨Z1830,(R Z5626 u103 103),Z1830,Z1830⟩,⟨(R Z2677 u120 120),Z6856,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4234,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1198 u88 88),(R Z5264 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2003 u35 35),Z5774,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u106 Z2978 106),Z7351,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4451,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1396,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1396,Z1396⟩,⟨(R u60 Z2259 60),Z6212,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,Z7523,Z3320,Z3320⟩⟩,⟨⟨Z605,Z4932,Z605,Z605⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6568 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,(R Z5195 u20 20),Z1030,Z1030⟩,⟨(R u99 Z1851 99),(R Z5664 u103 103),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2754,(R Z6941 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z321 u8 8),Z4314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1278,Z5298,Z1278,Z1278⟩,⟨(R u72 Z2069 72),(R Z5830 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7404 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4506,Z543,Z543⟩,⟨(R u60 Z1420 60),Z5432,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),(R Z6296 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R Z7587 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,Z4954,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5537,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3654,(R Z7847 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4062,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5698 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2796 63),(R Z7166 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4351,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1329,(R Z5330 u20 20),Z1329,Z1329⟩,⟨(R u106 Z2178 106),Z6012,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7447 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z562,Z4571,Z562,Z562⟩,⟨Z1460,Z5454,Z1460,Z1460⟩,⟨Z2382,Z6388,Z2382,Z2382⟩,⟨Z3464,(R Z7717 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4974,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1639,(R (R Z5562 u103 103) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R Z6749 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5002,Z924,Z924⟩,⟨Z1754,(R Z5604 u120 120),Z1754,Z1754⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6789 u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4195,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1155 24),Z5248,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨Z2852,(R Z7297 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z488,Z4414,Z488,Z488⟩,⟨Z1376,(R Z5371 u20 20),Z1376,Z1376⟩,⟨(R u99 Z2230 99),Z6132,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7479 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z583,(R Z4714 u120 120),Z583,Z583⟩,⟨(R u93 Z1493 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2458 u64 64),Z6524,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3546,Z7797,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5030 u103 103),Z980,Z980⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4247,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u24 Z1205 24),Z5272,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2033,(R Z5784 u120 120),Z2033,Z2033⟩,⟨(R u106 Z2991 106),Z7377,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z518,Z4463,Z518,Z518⟩,⟨Z1406,(R (R Z5408 u20 20) u120 120),Z1406,Z1406⟩,⟨(R u106 Z2269 106),(R Z6236 u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3328,Z7542,Z3328,Z3328⟩⟩,⟨⟨(R Z612 u80 80),(R Z4938 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5521,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2494 49),Z6616,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,(R Z7829 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),(R (R Z5200 u20 20) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1855,Z5670,Z1855,Z1855⟩,⟨Z2768,Z7029,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z328 72),Z4322,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1293 93),Z5305,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5864 u120 120),Z2083,Z2083⟩,⟨(R Z3051 u127 127),(R Z7412 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨(R u60 Z1429 60),Z5437,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),(R Z6324 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,Z7616,Z3384,Z3384⟩⟩,⟨⟨Z747,(R Z4958 u103 103),Z747,Z747⟩,⟨(R u93 Z1580 93),(R Z5543 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3674,(R Z7852 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4070,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u24 Z1107 24),Z5223,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,(R Z5709 u103 103),Z1924,Z1924⟩,⟨(R u63 Z2804 63),Z7183,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4363,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1343,(R Z5335 u20 20),Z1343,Z1343⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6028 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7452 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,(R Z4591 u103 103),Z567,Z567⟩,⟨(R Z1464 u124 124),Z5459,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3471,Z7723,Z3471,Z3471⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5575,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6763 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6775,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4083,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1131,Z5229,Z1131,Z1131⟩,⟨Z1945,(R Z5717 u103 103),Z1945,Z1945⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7192 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4378,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z5347 u20 20),Z1351,Z1351⟩,⟨(R Z2210 u35 35),Z6064,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7466 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z572,Z4614,Z572,Z572⟩,⟨(R u29 Z1475 29),Z5467,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2397 45),Z6432,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,(R Z7732 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z934,(R Z5008 u120 120),Z934,Z934⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5613 u120 120),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z244 u77 77),Z4210,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1187,(R Z5254 u120 120),Z1187,Z1187⟩,⟨(R Z1974 u110 110),Z5756,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2895 49),(R Z7303 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4431,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1384,(R (R Z5378 u20 20) u120 120),Z1384,Z1384⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z591,Z4924,Z591,Z591⟩,⟨(R u29 Z1501 29),(R Z5499 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z6541,Z2467,Z2467⟩,⟨Z3564,(R Z7807 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,(R Z5043 u120 120),Z1017,Z1017⟩,⟨(R Z1839 u35 35),Z5654,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2719 113),Z6874,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4270 u20 20),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5280,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2042,(R Z5803 u120 120),Z2042,Z2042⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7387 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z533,Z4490,Z533,Z533⟩,⟨Z1411,Z5421,Z1411,Z1411⟩,⟨Z2277,Z6264,Z2277,Z2277⟩,⟨Z3341,(R Z7551 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4944 u20 20) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R Z7836 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5209,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z5678,Z1860,Z1860⟩,⟨(R Z2784 u120 120),(R Z7080 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,Z4334,Z340,Z340⟩,⟨Z1315,(R Z5317 u20 20),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5976,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),(R Z7437 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z555,(R Z4538 u120 120),Z555,Z555⟩,⟨Z1444,Z5444,Z1444,Z1444⟩,⟨(R u109 Z2322 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R Z7631 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4966,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5551 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,Z4992,Z901,Z901⟩,⟨(R Z1733 u42 42),(R Z5594 u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2588 49),(R Z6780 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z184 72),Z4099,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1142 u88 88),Z5235,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,Z5723,Z1949,Z1949⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7200 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4391 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5358 u20 20),Z1356,Z1356⟩,⟨(R Z2215 u35 35),Z6088,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3202,(R Z7470 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z576,(R (R Z4635 u103 103) u120 120),Z576,Z576⟩,⟨(R u93 Z1484 93),(R Z5473 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6448 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,Z7749,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z5017 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5620,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2670,Z6843,Z2670,Z2670⟩⟩,⟨⟨(R Z270 u8 8),Z4219,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1195 u88 88),(R Z5260 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1998 u35 35),(R Z5763 u103 103),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2946,Z7330,Z2946,Z2946⟩⟩,⟨⟨(R u106 Z501 106),Z4446,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1391,(R (R Z5386 u20 20) u120 120),Z1391,Z1391⟩,⟨(R u60 Z2250 60),Z6184,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z7514,Z3317,Z3317⟩⟩,⟨⟨Z599,Z4928,Z599,Z599⟩,⟨(R u29 Z1507 29),Z5511,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6556,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3575,(R Z7814 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R Z5052 u120 120),Z1024,Z1024⟩,⟨(R u99 Z1848 99),(R Z5659 u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2748,(R Z6880 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z315,(R Z4295 u20 20),Z315,Z315⟩,⟨(R u29 Z1255 29),(R Z5287 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2055 u8 8),(R Z5812 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u63 Z3018 63),(R Z7396 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z539,(R Z4497 u120 120),Z539,Z539⟩,⟨Z1416,(R Z5427 u120 120),Z1416,Z1416⟩,⟨(R Z2293 u124 124),Z6284,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,(R Z7565 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4950 u20 20),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5533,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6652 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,Z7844,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4055,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u63 Z2789 63),Z7154,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u72 Z383 72),Z4346,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1323,(R (R Z5323 u20 20) u120 120),Z1323,Z1323⟩,⟨(R u106 Z2171 106),Z6000,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3068 60),(R (R Z7443 u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z559,(R Z4558 u103 103),Z559,Z559⟩,⟨Z1451,Z5449,Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z6376,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,Z7708,Z3460,Z3460⟩⟩,⟨⟨Z784,Z4970,Z784,Z784⟩,⟨(R u24 Z1620 24),Z5557,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2532 49),(R Z6708 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4997,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u42 42),(R Z5600 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6786 u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z191,Z4115,Z191,Z191⟩,⟨(R Z1147 u88 88),Z5242,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z5730 u103 103),Z1957,Z1957⟩,⟨Z2846,(R Z7286 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4405 u120 120),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1368,(R Z5367 u20 20),Z1368,Z1368⟩,⟨(R u99 Z2224 99),Z6108,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7475 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z4687,Z580,Z580⟩,⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2450,Z6512,Z2450,Z2450⟩,⟨Z3528,Z7761,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,Z5024,Z968,Z968⟩,⟨Z1831,(R (R Z5628 u103 103) u120 120),Z1831,Z1831⟩,⟨(R Z2678 u124 124),Z6857,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4235,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1199 u88 88),Z5266,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,(R Z5775 u120 120),Z2030,Z2030⟩,⟨Z2979,(R Z7361 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4454 u120 120),Z512,Z512⟩,⟨Z1400,(R Z5403 u20 20),Z1400,Z1400⟩,⟨Z2260,Z6216,Z2260,Z2260⟩,⟨Z3323,Z7539,Z3323,Z3323⟩⟩,⟨⟨Z606,(R Z4933 u120 120),Z606,Z606⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5516,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2491 49),Z6604,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3593,Z7823,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R Z5196 u20 20),Z1031,Z1031⟩,⟨(R u99 Z1852 99),Z5666,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2755,(R Z6944 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R Z323 u8 8),Z4315,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5299 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),(R (R Z5833 u103 103) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7406 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z544,Z4507,Z544,Z544⟩,⟨(R u60 Z1423 60),Z5433,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),(R Z6300 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,Z7613,Z3375,Z3375⟩⟩,⟨⟨Z729,Z4955,Z729,Z729⟩,⟨(R u29 Z1567 29),(R Z5538 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3658,(R Z7848 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4063,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1096 24),(R Z5218 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1880 45),Z5700,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2797,Z7168,Z2797,Z2797⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4354 u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1330,(R Z5331 u20 20),Z1330,Z1330⟩,⟨(R u106 Z2182 106),Z6016,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7448 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z563,(R Z4575 u120 120),Z563,Z563⟩,⟨(R Z1461 u124 124),Z5455,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,Z7718,Z3465,Z3465⟩⟩,⟨⟨(R Z802 u8 8),(R Z4975 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1645,(R Z5564 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z6753,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z5003,Z930,Z930⟩,⟨(R Z1761 u97 97),Z5606,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2614 113),(R Z6791 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4198,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1158 24),Z5249,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1966,(R Z5743 u120 120),Z1966,Z1966⟩,⟨(R u24 Z2853 24),(R Z7299 u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u106 Z489 106),Z4415,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1380,(R Z5373 u20 20),Z1380,Z1380⟩,⟨(R u99 Z2232 99),Z6140,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7480 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z584,(R Z4715 u120 120),Z584,Z584⟩,⟨(R u93 Z1495 93),(R Z5486 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2459 u64 64),Z6525,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3547,Z7798,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R Z5031 u103 103),Z984,Z984⟩,⟨Z1835,(R Z5643 u120 120),Z1835,Z1835⟩,⟨(R Z2705 u61 61),Z6865,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4254 u20 20),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u24 Z1210 24),(R Z5273 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2035,(R Z5790 u103 103),Z2035,Z2035⟩,⟨(R Z2994 u124 124),Z7378,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z519,Z4471,Z519,Z519⟩,⟨Z1407,(R Z5410 u20 20),Z1407,Z1407⟩,⟨(R u106 Z2270 106),Z6240,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,Z7543,Z3331,Z3331⟩⟩,⟨⟨(R Z613 u80 80),(R Z4939 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6620,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R Z7832 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z5202 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1856,(R Z5672 u103 103),Z1856,Z1856⟩,⟨Z2780,(R Z7069 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z329 72),Z4326,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1304,(R Z5308 u120 120),Z1304,Z1304⟩,⟨(R Z2107 u42 42),Z5956,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3054 60),(R Z7416 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z548,(R Z4523 u103 103),Z548,Z548⟩,⟨(R u60 Z1432 60),Z5438,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6328 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,(R Z7617 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z748,Z4960,Z748,Z748⟩,⟨(R u93 Z1581 93),Z5545,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6681,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4071,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u24 Z1108 24),Z5224,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,Z5711,Z1936,Z1936⟩,⟨(R u63 Z2805 63),(R Z7187 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4370,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1347,(R (R Z5336 u20 20) u120 120),Z1347,Z1347⟩,⟨(R (R u106 Z2187 106) u110 110),Z6036,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7461 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,Z4599,Z568,Z568⟩,⟨(R Z1465 u124 124),(R Z5460 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2393 45),Z6412,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3488,Z7725,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5577 u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6764 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4987 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6777,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z179 72),Z4087,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1138,Z5230,Z1138,Z1138⟩,⟨Z1946,Z5719,Z1946,Z1946⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7194 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4382,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5348 u20 20) u120 120),Z1353,Z1353⟩,⟨(R Z2211 u35 35),Z6072,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7467 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4615,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6436,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,Z7741,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5010,Z936,Z936⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5615,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u60 Z2633 60),Z6840,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1191,Z5256,Z1191,Z1191⟩,⟨(R Z1975 u110 110),(R Z5757 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2921 113),(R Z7305 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z497 78),Z4434,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1385,(R Z5380 u20 20),Z1385,Z1385⟩,⟨Z2247,(R Z6168 u64 64),Z2247,Z2247⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7486 u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z593,Z4925,Z593,Z593⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,Z6544,Z2469,Z2469⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z5045,Z1018,Z1018⟩,⟨(R u99 Z1845 99),(R Z5655 u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2726 113),Z6875,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4274 u20 20),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z5281 u120 120),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2044,Z5805,Z2044,Z2044⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7388,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z534,Z4491,Z534,Z534⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R u106 Z2279 106),Z6272,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z714 78),(R Z4946 u20 20),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1554 29),(R Z5528 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6640,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7839 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,(R Z5681 u103 103),Z1861,Z1861⟩,⟨Z2785,Z7087,Z2785,Z2785⟩⟩,⟨⟨Z343,Z4335,Z343,Z343⟩,⟨Z1316,(R Z5318 u20 20),Z1316,Z1316⟩,⟨(R u106 Z2164 106),Z5980,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3062 60),(R Z7438 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z556,(R Z4539 u120 120),Z556,Z556⟩,⟨Z1445,Z5445,Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6352,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7705,Z3434,Z3434⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4967,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1606,Z5553,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6697 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z903,Z4993,Z903,Z903⟩,⟨(R Z1734 u42 42),Z5596,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2590 49),(R Z6782 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4102,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1143 u88 88),Z5236,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R Z5726 u103 103),Z1950,Z1950⟩,⟨Z2841,Z7207,Z2841,Z2841⟩⟩,⟨⟨(R Z455 u77 77),Z4399,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1358,(R (R Z5359 u20 20) u120 120),Z1358,Z1358⟩,⟨(R u99 Z2217 99),Z6092,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3207 u110 110),(R Z7472 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z577,(R Z4643 u103 103),Z577,Z577⟩,⟨(R u93 Z1485 93),Z5475,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6496,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3503,(R Z7753 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),Z5019,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R Z5621 u120 120),Z1818,Z1818⟩,⟨(R (R Z2675 u120 120) u124 124),Z6846,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4223 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1196 u88 88),Z5262,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,(R (R Z5764 u103 103) u120 120),Z2001,Z2001⟩,⟨(R u60 Z2959 60),(R Z7331 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 Z502 78),Z4447,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1394,(R Z5388 u20 20),Z1394,Z1394⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3318,Z7520,Z3318,Z3318⟩⟩,⟨⟨Z600,(R Z4929 u103 103),Z600,Z600⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6560,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3578,Z7818,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1025,(R Z5193 u20 20),Z1025,Z1025⟩,⟨(R u99 Z1849 99),Z5661,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2749,(R Z6936 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z318,(R (R Z4298 u20 20) u120 120),Z318,Z318⟩,⟨(R u29 Z1260 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2056 u8 8),(R (R Z5824 u103 103) u120 120),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z3045,(R Z7397 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z541,(R Z4498 u120 120),Z541,Z541⟩,⟨(R u60 Z1417 60),Z5429,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z6288,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4952,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1564 29),(R Z5534 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R Z7845 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4058 u20 20),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1083 93),(R Z5214 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1870,(R Z5694 u120 120),Z1870,Z1870⟩,⟨(R u63 Z2792 63),(R Z7157 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u72 Z386 72),Z4347,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1327,(R Z5327 u20 20),Z1327,Z1327⟩,⟨(R u106 Z2176 106),Z6004,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3072 60),(R Z7445 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z560,(R Z4559 u103 103),Z560,Z560⟩,⟨Z1453,(R Z5450 u120 120),Z1453,Z1453⟩,⟨(R u45 Z2332 45),Z6380,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3462,Z7710,Z3462,Z3462⟩⟩,⟨⟨Z787,(R Z4971 u103 103),Z787,Z787⟩,⟨(R u24 Z1623 24),(R Z5560 u103 103),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2549 113),(R Z6712 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,(R Z4998 u120 120),Z920,Z920⟩,⟨(R u106 Z1749 106),Z5602,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2605 113),(R Z6787 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,(R Z4190 u20 20),Z194,Z194⟩,⟨Z1148,(R Z5243 u120 120),Z1148,Z1148⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨(R u24 Z2847 24),(R Z7294 u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4406 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1369,(R Z5368 u20 20),Z1369,Z1369⟩,⟨Z2225,Z6116,Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7477 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z581,(R Z4695 u120 120),Z581,Z581⟩,⟨(R u93 Z1490 93),(R Z5482 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2453,Z6516,Z2453,Z2453⟩,⟨Z3531,(R Z7762 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z5025 u120 120),Z972,Z972⟩,⟨Z1832,(R Z5630 u103 103),Z1832,Z1832⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6862 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4239 u120 120),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨Z2031,(R Z5779 u120 120),Z2031,Z2031⟩,⟨(R u106 Z2989 106),Z7370,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z513,(R Z4455 u120 120),Z513,Z513⟩,⟨Z1401,(R (R Z5404 u20 20) u120 120),Z1401,Z1401⟩,⟨(R u60 Z2261 60),Z6220,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨Z607,Z4935,Z607,Z607⟩,⟨(R u93 Z1530 93),(R Z5517 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6608,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3595,Z7825,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,(R Z5198 u20 20),Z1035,Z1035⟩,⟨(R u99 Z1853 99),Z5667,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2756,Z6951,Z2756,Z2756⟩⟩,⟨⟨(R Z324 u8 8),Z4318,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1286 93),Z5301,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),(R Z5853 u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3049 u124 124),(R Z7409 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z545,Z4514,Z545,Z545⟩,⟨Z1425,Z5434,Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R Z6312 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨Z745,Z4956,Z745,Z745⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5540,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6672 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3671,Z7849,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4066,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1099 24),Z5220,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1906 109),(R Z5703 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R Z7173 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4355 u120 120),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1333,(R (R Z5332 u20 20) u103 103),Z1333,Z1333⟩,⟨(R (R u106 Z2183 106) u110 110),Z6020,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7449 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z565,Z4583,Z565,Z565⟩,⟨(R Z1462 u124 124),(R Z5456 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2384 45),Z6396,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3467,Z7719,Z3467,Z3467⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4977,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5572,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6757,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R Z5004 u103 103),Z931,Z931⟩,⟨(R u99 Z1799 99),Z5608,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6798,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R Z5250 u103 103),Z1161,Z1161⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R u24 Z2856 24),(R Z7300 u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z491 78),Z4421,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1381,(R (R Z5374 u20 20) u103 103),Z1381,Z1381⟩,⟨(R u99 Z2233 99),Z6144,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3306,(R Z7481 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z585,(R Z4921 u20 20),Z585,Z585⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2460 u64 64),Z6528,(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3550,Z7801,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,(R (R Z5032 u103 103) u120 120),Z985,Z985⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6868 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4258 u20 20),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u24 Z1216 24),Z5275,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2036,(R Z5791 u103 103),Z2036,Z2036⟩,⟨Z2999,Z7379,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4479,Z522,Z522⟩,⟨Z1408,(R (R Z5413 u20 20) u120 120),Z1408,Z1408⟩,⟨(R u106 Z2272 106),Z6244,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3333,Z7544,Z3333,Z3333⟩⟩,⟨⟨(R Z614 u80 80),(R Z4941 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5523,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2497 49),Z6624,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,Z7833,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R Z5203 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1857,Z5674,Z1857,Z1857⟩,⟨(R Z2781 u120 120),(R Z7072 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4327,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,(R Z5313 u20 20),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5960,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3055 60),(R Z7419 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨Z1440,(R Z5439 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z6332 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,Z7625,Z3413,Z3413⟩⟩,⟨⟨Z750,Z4961,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5546,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6684,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4074,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1111 24),Z5225,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R u63 Z2807 63),(R Z7188 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z406,Z4374,Z406,Z406⟩,⟨Z1348,(R Z5340 u20 20),Z1348,Z1348⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6044 u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3158,(R Z7462 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z569,Z4603,Z569,Z569⟩,⟨(R u29 Z1468 29),Z5462,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6420,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3489,(R Z7726 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5579,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6768,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35591 ok35591)
