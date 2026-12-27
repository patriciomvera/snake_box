import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 123155772080156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 116556554731598) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887))) (node (node (lf 109960357789828) (lf 3318163) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318524510351) (lf 109963377180726) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 7305649321597894688782) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 7527172387765978988572) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1130517866685792292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 891813892295540772) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 864785697394393132) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056347) (lf 1008918473160097832) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 114359611818052) (lf 2056395) (lf 2056395)) (node (lf 17047486656) (lf 1062968271127281712) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 139648580960286) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 1130494775062216712) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 9002758780282980319240) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 112163608428616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298815628) (lf 1130531059349127182) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307833233612) (lf 7674584206371291693076) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108525670533) (lf 14362001443) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 7822194193255813709854) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419007622332438) (lf 1130512369261789222) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 8781541981979301953572) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579351) (lf 918833290969448500) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 7527172396562072010796) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 118760544624710) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 118761215950928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 1071941932593037320) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1044909887320522760) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 1015886) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465229) (lf 1044920335634071572) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452463) (lf 8560027923010472411158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 864780749122306076) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 918821190637289502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 936845489918836784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 828759099599880230) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 417827) (lf 112155421147171) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 918829986730311726) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 1062963871671484496) (lf 17114603743) (lf 17114603743)) (node (lf 3408153) (lf 936857579513495620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 116559910174766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211819656) (lf 138001058463756) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 860233) (lf 8560027917512914272268) (lf 860233) (lf 860233))) (node (node (lf 9961593105864873598982) (lf 116561319460899) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716799950764785700) (lf 774704900767809564) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5839167571) (lf 1130531059885998102) (lf 5839167571) (lf 5839167571)) (node (lf 7047094321) (lf 747687702660694052) (lf 7047094321) (lf 7047094321))) (node (node (lf 963870385950048390) (lf 89620801880094) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007659) (lf 918833285130780712) (lf 1007659) (lf 1007659)) (node (lf 680011) (lf 108864000450630) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 1108004266729979942) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026919682161262724) (lf 116559172304980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 9371846809433940754486) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 1130533264412213352) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 1071975472529522768) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 94568603549726) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 129752774959212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 972859992011096072) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 117659958689846) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 738675560569667598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 8707601871202370748430) (lf 1941613) (lf 1941613))) (node (node (lf 1946329107) (lf 12885450816) (lf 1946329107) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 918820094212669468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854716114) (lf 1062939682415673380) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134706483601589) (lf 1062950678135930916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537312397) (lf 94568939372588) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 139646433083432) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 127553751547972) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 9003056039848619868208) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 12214255656) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 85221278515208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 9002803816279254106120) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932933) (lf 3178869) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 123158724870216) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784527) (lf 1130534357884059662) (lf 52232238784527) (lf 52232238784527)) (node (lf 1067481769849749676) (lf 972874286467776532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954848892909928580) (lf 15033172035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 783713204902936606) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1044926383417786406) (lf 122610110881991) (lf 122610110881991)) (node (lf 65428660084791) (lf 8560226089090658467876) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15100797085) (lf 98966986260532) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 7896125292435443646508) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 127557845844072) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 11543363628) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532530700077006856) (lf 1107970729612066824) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 972891877848776712) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 14228095060) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 1071941933398343700) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 9076590800270807924758) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832447049751) (lf 107212853329948) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 783720896249823272) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1044931880975925296) (lf 123709622509769) (lf 123709622509769)) (node (lf 25233899636) (lf 9002803832771928522790) (lf 25233899636) (lf 25233899636))) (node (node (lf 1466531) (lf 963882476215304259) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 954858786836348974) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1098992668690514000) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 1044949469739221060) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 139649654702126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874766045320) (lf 1130512367516958732) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 128108541542600) (lf 118759604977676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86871016292486) (lf 10940039198) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 85767141785628) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1130538756467507222) (lf 16309199059) (lf 16309199059)) (node (lf 1657385142991847472) (lf 8560036937906308562980) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 18790662164) (lf 107214061027368) (lf 18790662164) (lf 18790662164)) (node (lf 1548459) (lf 100060793061416) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 14497022107) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 936849889374634032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88858040197222780681601030) (lf 86871887822876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559225) (lf 918839885421969472) (lf 12953559225) (lf 12953559225)) (node (lf 1843409) (lf 1130537662458789992) (lf 1843409) (lf 1843409)) (node (lf 3162407) (lf 8781695128555888640080) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 105563719991326) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 698136016694919176) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 972867688592605192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 109964048269376) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960662733) (lf 101165472792590) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 8560081961807954444302) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687637) (lf 13691543628) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258023) (lf 1144000075715805212) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364884) (lf 1130537657895387172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706416484532) (lf 936838887815807012) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 121506572181645) (lf 94568939749420) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1144037459110920232) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 130852286480452) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 108863999754308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 639016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 936833943771676680) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 118759604944904) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3309943) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 116561923440716) (lf 35737416605737) (lf 35737416605737)) (node (lf 61029271330887) (lf 101165472841748) (lf 61029271330887) (lf 61029271330887)) (node (lf 8523735119) (lf 1098997066267262996) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 1015875) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 7527091324072197799966) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 1071947981182058534) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421687) (lf 9076734923155465437220) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15033680028) (lf 918839882200670272) (lf 15033680028) (lf 15033680028)) (node (lf 4228309023) (lf 819750794927980590) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 1098987171132375110) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 135254427238518) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 11543740460) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 1130484879725854732) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 9076861008551869251592) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 747682760361295894) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449976913) (lf 9076734915458884042774) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782145171) (lf 107212853706780) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 810743593928343592) (lf 516157) (lf 516157)) (node (lf 123159866671304) (lf 1071953478740197424) (lf 123159866671304) (lf 123159866671304)) (node (lf 1040507) (lf 1044936279760633894) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 900818889842688052) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 127557845606504) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490077) (lf 1108015258624950340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 112162266251316) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 138003205947404) (lf 5302214667) (lf 5302214667)) (node (lf 15638249672) (lf 1062968268711362572) (lf 15638249672) (lf 15638249672))) (node (node (lf 783713206178758790) (lf 1597480) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 6715398554930970476572) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 1130500274499485732) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 7305703376888051138596) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 112163272884264) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 954873077803057192) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 129754721378412) (lf 1810587) (lf 1810587)) (node (lf 17114783935) (lf 1098979475960266800) (lf 17114783935) (lf 17114783935))) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581241) (lf 8265105225299742343240) (lf 1581241) (lf 1581241)) (node (lf 942115) (lf 1130534364192292972) (lf 942115) (lf 942115)) (node (lf 3309863) (lf 1071984269159415912) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 698140414741495816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 828753600028393480) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 117660629778496) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 936833944174329870) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315497005) (lf 6125057704176870785044) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626131) (lf 1597518) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 86869740421150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 101166211096614) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800691) (lf 7674737337554715590692) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399830) (lf 107214061289518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 7822203208151649861676) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 135250333057092) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 129754720993348) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 1015848) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 1044920334828765192) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1098979473275912200) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 11215908654132681343016) (lf 139651667968076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100948774286038799349235726) (lf 1130512368053829652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61030076637231) (lf 828752501456273430) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3691241495) (lf 17047249022) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 7822320294045380313118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 96767425675312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 1108004266595762212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033958556) (lf 105564056027200) (lf 15033958556) (lf 15033958556)) (node (lf 8523341855) (lf 7527172397661583638574) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 118761215713360) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 1108013064030961768) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577741) (lf 105564793733166) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 747682759690207244) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 828752500785184780) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 711654505716105244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097868) (lf 891797948437413910) (lf 15034097868) (lf 15034097868)) (node (lf 7449747505) (lf 9076861016248450646038) (lf 7449747505) (lf 7449747505))) (node (node (lf 118209782145159) (lf 878296495940796446) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 95662746484776) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1107982275759226928) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 936839987327434790) (lf 2056435) (lf 2056435))) (node (node (lf 125906229436549) (lf 117660831105102) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028272) (lf 918833288352202804) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 130856380489838) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 1098997069622706246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751537157) (lf 3391835) (lf 2751537157) (lf 2751537157)) (node (lf 91276186993368266130636814) (lf 123157382692916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1130533258238197772) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 6125057700878335901710) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5570207763) (lf 11678277678) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 783712105391308828) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 891802896575283236) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 8781442902787499622436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 1144024264971190312) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 138005085356148) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 8560226095687728234544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819750800901554310) (lf 112160655638556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 112158508171340) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 8781713156148537688168) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 10469998620) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 1144031961553010774) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1108016360619688046) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3375457) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403519221931) (lf 112162400469046) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 1107970729880502284) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7674584203072756809742) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 900805695703154716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771155) (lf 118758262923300) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 936849888569327652) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237020685) (lf 864785690951942188) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150015983770) (lf 112158508154920) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 138002668585028) (lf 1663131) (lf 1663131)) (node (lf 17047486656) (lf 1108004267401068592) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 11543085096) (lf 11611234443) (lf 11611234443)) (node (lf 127007083520135) (lf 792718755695558664) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 828759097586614280) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 13422411848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 1062934733740933134) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307833233580) (lf 972867689397911572) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136348821) (lf 14362632278) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 7379481342685233922078) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 936839992360697894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 9002902910864219226148) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579343) (lf 918841538447507508) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 900814488709169196) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 138003206422598) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 1044949475108126800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 105564659515436) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 1130534357481406472) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 7674737322161552801800) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886352046) (lf 17046683726) (lf 12886352046) (lf 12886352046)) (node (lf 53331750412361) (lf 1130531059751780372) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017663206) (lf 972868789043773462) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47830836371475) (lf 864776894858919964) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 7896125284738862252062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130517867491098672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 7674638259462424887334) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 918829989817319470) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1130533262801600592) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 118760543928388) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 117659421818926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 85221546950668) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 860201) (lf 8781388846397831544844) (lf 860201) (lf 860201))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950764785684) (lf 783712100156768284) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839151123) (lf 1062934734277804054) (lf 5839151123) (lf 5839151123)) (node (lf 1657385143260479568) (lf 7305658340891777351716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 963870386419851398) (lf 1144003926154002462) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 954862082686615592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007699) (lf 138001998348358) (lf 1007699) (lf 1007699)) (node (lf 14020088513050138345532) (lf 9076861025044543668262) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 116561319788628) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 918834384776822838) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 1071984265065775208) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 1098997070293794896) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 95668115193886) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 130852286586990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 6493992579054663139336) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 123157516910646) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 1130493675953225742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501035) (lf 8781388847497343172622) (lf 8389501035) (lf 8389501035))) (node (node (lf 46731190509587) (lf 13422362659) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 85770229104668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990910679573217428) (lf 1130533259848810532) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 134705544077493) (lf 1071957877390688292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12684861589) (lf 107213927071788) (lf 12684861589) (lf 12684861589)) (node (lf 4362575901) (lf 116556554731560) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 138004279394372) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 8781713125362212110384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 12885426216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 137997836648456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 101164197117960) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3195253) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 13422788680) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 1107970730014720014) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307430383788) (lf 936849887495585812) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954862087519248530) (lf 15033983072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 1130531060959739942) (lf 135804653084887) (lf 135804653084887)) (node (lf 69826975031351) (lf 8707800041680603316260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15101075615) (lf 900819991971561526) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 918828890305691692) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 129756869099628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 1130538755527983112) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3441021) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7717969971) (lf 139652204838996) (lf 7717969971) (lf 7717969971)) (node (lf 6510223437) (lf 1130534358286712852) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 936849887629803542) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84023517546408279781031942) (lf 954852741669879836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630964) (lf 900814488306286632) (lf 12416630964) (lf 12416630964)) (node (lf 123709622493385) (lf 1130531061630828592) (lf 123709622493385) (lf 123709622493385)) (node (lf 25233899624) (lf 101166210383910) (lf 25233899624) (lf 25233899624))) (node (node (lf 1351717) (lf 963882483530252364) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 7527172400960118521908) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1130537660848177232) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1098992666072973380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 936833944040112140) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 1062950676525318156) (lf 15638249700) (lf 15638249700))) (node (node (lf 95667109314694) (lf 10603749406) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 85770228793372) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 1657384043480219696) (lf 8781397866791225835556) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 18790662152) (lf 100059182333987) (lf 18790662152) (lf 18790662152)) (node (lf 1548443) (lf 1144014369366392872) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 16846094520) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 118759605272624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 10469310492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581245) (lf 918844283468480584) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 1108013062084804712) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 8781713142954398154832) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 1130481580922486792) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971407) (lf 112163071557696) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 85221681168398) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 8781442890692871716878) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190509573) (lf 13690830915) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 774706000279437342) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716052) (lf 1107975678689460260) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1103514964915290292) (lf 118758262210596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8117414155484147122316) (lf 107213927448620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 139646433460264) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 138004682096708) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 114361557975108) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 14227767336) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 1130517864806744072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1044936277747367944) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288703017) (lf 117661435084876) (lf 3288703017) (lf 3288703017)) (node (lf 52232104501263) (lf 138001058529300) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 9076861015148939018260) (lf 8523735087) (lf 8523735087))) (node (node (lf 2080563219) (lf 1597564) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418967) (lf 7822239229252087496734) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 1130537658029604902) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 1044953871812460580) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 123158188507292) (lf 918841539252813888) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1130537660177088582) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 1062977067757174888) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 139649520484396) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 698140415009931276) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 6051171644292049518604) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282388627) (lf 15033401440) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 792718756635082774) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976881) (lf 1098997066401480726) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615985488007) (lf 1144003926019784732) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 819750793317302312) (lf 499763) (lf 499763)) (node (lf 778333) (lf 1130534360165761072) (lf 778333) (lf 778333)) (node (lf 1007731) (lf 1062950678270148646) (lf 1007731) (lf 1007731))) (node (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 918833285265195060) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 138004280311912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 972891882009526342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 12080234548) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1044920335097200652) (lf 15772262603) (lf 15772262603)) (node (lf 15638233288) (lf 9076861010750892507148) (lf 15638233288) (lf 15638233288))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 7379481341585722294300) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 101166076878884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 7674638258362913259556) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 13086867496) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 963880277192015912) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 138004548485228) (lf 1827027) (lf 1827027)) (node (lf 17114718431) (lf 1107986675215024176) (lf 17114718431) (lf 17114718431))) (node (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581233) (lf 9371954905720602493000) (lf 1581233) (lf 1581233)) (node (lf 106994141370981130044981282) (lf 1099008061853302892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1108013066178445416) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 117658348077086) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3391851) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697804) (lf 1130517865209397262) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792233005) (lf 6493992585651732906004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 14228414548) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 6715389548831227346974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426780905495) (lf 91269867536422) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 972886382169604132) (lf 7986896983) (lf 7986896983))) (node (node (lf 10551960982613777399822) (lf 819754099167117364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 138005219033156) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 134152767569988) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 17046683688) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1130531058946473992) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 891787497708224520) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 14227767374) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 936833944576983060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 7305649325995941199894) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5838725143) (lf 734173611149213724) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 138000521003056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 8707908128071660404772) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 303139) (lf 1144019866924638272) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 900815588220796974) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 138003206504528) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 1071986466035187820) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 109962840309806) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 792718755963994124) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 936833944711200790) (lf 15034097864) (lf 15034097864)) (node (lf 7315726417) (lf 9076870023447705403414) (lf 7315726417) (lf 7315726417))) (node (node (lf 819742003734659206) (lf 810737553727979550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516123) (lf 954858784151683112) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1130538758212337712) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 972886382303821862) (lf 2056427) (lf 2056427))) (node (node (lf 810742502000967812) (lf 10939760718) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011888) (lf 7379562420672666271798) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321425) (lf 138005085618292) (lf 15101321425) (lf 15101321425)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899282953) (lf 3440987) (lf 4899282953) (lf 4899282953)) (node (lf 91277957943850287122169894) (lf 12080611380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 1071941932861472780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 6493992582353198022670) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 7527082315773431414812) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 891802894427799588) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9002803831672416895012) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 112155421147176) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 135252279517302) (lf 1728715) (lf 1728715)) (node (lf 17114603713) (lf 8707800048277673082928) (lf 17114603713) (lf 17114603713))) (node (node (lf 1035927981531652258) (lf 10469621788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 1144026463994495052) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1108015258960576620) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 9076861061328427384936) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 139648446742556) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 85221547401228) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515))) (node (node (lf 13422895238) (lf 3408225) (lf 13422895238) (lf 13422895238)) (node (lf 105015240155303) (lf 12214452278) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 698139315632504846) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 972867688995258382) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9371846795140289593372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 1044925283906158628) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 118759605174308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606868) (lf 918828892922937388) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 1144026463994478632) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 14496784452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17047486656) (lf 8707908134668730171440) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 11677319208) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 1130500272620437512) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 972874285662470152) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3457393) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 61028331806791) (lf 1130533258372415502) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 8560027921910960783380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 14362001475) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 783713201815928862) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 1130517866820010022) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 9076689887159191650340) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 954862087988478004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 918828887218683948) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1044943975603830854) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1062963873617641552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1098963530357309448) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 972886380290555912) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886352044) (lf 117661971955796) (lf 12886352044) (lf 12886352044)) (node (lf 5436465225) (lf 1062934734143586324) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696983726) (lf 828759098526138390) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 918841536836894748) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 918821193724297246) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 118759068229680) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 972874287675736102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 954875276826345507) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 954858784151945262) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1071971070926241872) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 1044943972181000260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 123156980039726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874296258696) (lf 137998105083916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047028777) (lf 101164465553420) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911367) (lf 10469531676) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950764670996) (lf 900805692213231644) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102158438002440724053245970) (lf 1071941933532561430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657385143260479536) (lf 7674593222366639472676) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7896026205551422750854) (lf 94568939094056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 98964368425000) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 114361558589520) (lf 1007691) (lf 1007691)) (node (lf 114852565098911132447113276) (lf 101166881472560) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 117658683932758) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171377) (lf 1144014369366966326) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272273) (lf 1130534363923857512) (lf 15101272273) (lf 15101272273)) (node (lf 3309861) (lf 1108004269548552272) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 135250333098102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 828752500516749320) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221903) (lf 12214829110) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 747682759824424974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 9076536752677232869390) (lf 7315742797) (lf 7315742797))) (node (node (lf 3557007381) (lf 13422362691) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 1144000075715428380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 1071946881670430756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 1098979475154960420) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12684861581) (lf 954857689941966892) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 1008923970718318632) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 129752774836292) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 9076861030542101807152) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 13422362664) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 891797947497889800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 891813890416492552) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719401) (lf 139651399532616) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 747682760227078164) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 118759605043220) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 1015843) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 7527082316872943042590) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1062940781927301158) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213249465437307715638) (lf 8781587017975575740452) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 15101075613) (lf 100066497888310) (lf 15101075613) (lf 15101075613)) (node (lf 8523358271) (lf 954857687324721196) (lf 8523358271) (lf 8523358271)) (node (lf 6510338127) (lf 1071965573368102982) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 130856380727406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 117659287601196) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 698136016963354636) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1044953869933412360) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1130537656821645332) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 118759605059606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886417590) (lf 918828887084204072) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 1062946279485440048) (lf 123159866687700) (lf 123159866687700)) (node (lf 25233883240) (lf 936849888703545382) (lf 25233883240) (lf 25233883240))) (node (node (lf 29140078370853) (lf 1008918479804039244) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 7822320306140008218676) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1107999867945271376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 127557845188676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1130517865075179532) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 118756651597836) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95668115988618) (lf 13087522846) (lf 95668115988618) (lf 95668115988618)) (node (lf 99517816152213) (lf 7527046286976412385308) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 9002758795676143108132) (lf 1990771) (lf 1990771))) (node (node (lf 18790645768) (lf 109964249595944) (lf 18790645768) (lf 18790645768)) (node (lf 2056381) (lf 918844280247222312) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 127555698122856) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 1044936280431722544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 109959484915784) (lf 12953526449) (lf 12953526449)) (node (lf 843843) (lf 1130538761970434152) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 9076861048134287851600) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 112160789856286) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630687948871) (lf 698139315229851656) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 12885540928) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 891797947900542990) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 1044953870336065550) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 900806791724859422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 792724804284579878) (lf 1761367) (lf 1761367)) (node (lf 134705476960436) (lf 1044925280483311652) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1302559) (lf 918841538044854318) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 6715398563727063498796) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 134150821412932) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 14497022020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 14362001448) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 118757658787848) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1062950676256882696) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121271134789636) (lf 3408249) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 85222083821588) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 6125057705276382412822) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838659603) (lf 17046986878) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 7527136360068471586846) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1107976778201088038) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 1062968270321975332) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 123158188507292) (lf 954868679756505152) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 819750798014988334) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1107994370387132486) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 1071984267011932264) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 98967723868206) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 738675560435449868) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 3383707) (lf 43433863536651) (lf 43433863536651)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 101165472858134) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449944145) (lf 1108004265656238102) (lf 7449944145) (lf 7449944145))) (node (node (lf 118208171532423) (lf 1144000075715338268) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 900815587817930792) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1098975076504469552) (lf 761939) (lf 761939)) (node (lf 1007723) (lf 1071957877524906022) (lf 1007723) (lf 1007723))) (node (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 7822338320538517733428) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818512) (lf 129756868862060) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359007) (lf 8560226107782356140102) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 116560312827956) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 1130531059214909452) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 6051198666989325418510) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 783712102304301084) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 90170355908644) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 972874287541518372) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 123158389325864) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 1008916274136809512) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 130854233006190) (lf 1827019) (lf 1827019)) (node (lf 17114718399) (lf 972886382974910512) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338427527) (lf 105563585773596) (lf 127005338427527) (lf 127005338427527)) (node (lf 1597507) (lf 1144024264971616328) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 1108015265201700972) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 1335435) (lf 1335435)) (node (lf 7181033515) (lf 123155906297886) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821735768159698950) (lf 738675560167014408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 972868788104249352) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 12885917760) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 118757658837006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 828752501322055700) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 7379472335485979164702) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 137999849914406) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523800663) (lf 8560181053094384680996) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671546511) (lf 864790095440904244) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 7822230229749414133804) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 936857584546742342) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 95669054717996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 1062934733338279944) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 936823494653018120) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 14362001486) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 1130517865612050452) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 7674584207470803320854) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838659591) (lf 878296495806578716) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 900806795214782494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 891809493645049904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 9076843009546522525732) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 319523) (lf 918844280247222307) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 8265042160611307880494) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 1044949473161969744) (lf 8523603999) (lf 8523603999)) (node (lf 3195157) (lf 1099008063799459948) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 112161863598126) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1130500272888872972) (lf 128107668906121) (lf 128107668906121)) (node (lf 860263) (lf 7674584201973245181964) (lf 860263) (lf 860263))) (node (node (lf 9961593097067773902854) (lf 3539327) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 29140480991253) (lf 6715326497336932417564) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 118757658902550) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726385) (lf 6494001601647080685604) (lf 7315726385) (lf 7315726385))) (node (node (lf 963857191810515078) (lf 819744752982736926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 1144009971319816232) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 12349300804) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347548) (lf 8560226090190170095654) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026919682631049378) (lf 139646433083459) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 7896107283534492270646) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 138005219836022) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 1044953874765250640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169870) (lf 139650057355316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710733) (lf 1130534357749841932) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 828752500919402510) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 810733703155580956) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 1130512369127571492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566579) (lf 9076590807967389319204) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 954875276826345512) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 108862053597252) (lf 2056403) (lf 2056403)) (node (lf 2080992) (lf 8781587024572645507120) (lf 2080992) (lf 2080992))) (node (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 954875279510765644) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130538762238869612) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 9076870070726705397868) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 10603528222) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904130) (lf 90170356359204) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 828744803935240200) (lf 1990891) (lf 1990891))) (node (node (lf 13422895236) (lf 3440993) (lf 13422895236) (lf 13422895236)) (node (lf 97318524477583) (lf 116560447045686) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 698140415144149006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 8560027918612425900046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7822338307344378200092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 1130531060825522212) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676543674628493180980) (lf 1044936279626416164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478164998020038606860) (lf 918841537910636588) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 117653516173352) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 16846094404) (lf 1810525) (lf 1810525)) (node (lf 1835200) (lf 8781695110963702595632) (lf 1835200) (lf 1835200)))) (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 12080021544) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 101165472743432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 8560081958509419560968) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737416622125) (lf 117661166649416) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 1071941932995690510) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307833036972) (lf 828759098391920660) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 810733704834072708) (lf 15033720928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 7822203200455068467230) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 118758397141030) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260727) (lf 972891879727824932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12953313437) (lf 963869287243235380) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 7822338316140471222316) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1130531063107223622) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 1071971072872398928) (lf 3211529) (lf 3211529)))) (node (node (node (lf 738671712145571973) (lf 3227975) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532530700077023300) (lf 1130537656016338952) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040927463) (lf 8560181037701221892104) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 1130533258775068692) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877742) (lf 972874286601994262) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371463) (lf 85767142006812) (lf 47830836371463) (lf 47830836371463)) (node (lf 105565532897460) (lf 963857187447881758) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441764553) (lf 138003206242352) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986913385) (lf 8560081975002093977638) (lf 7986913385) (lf 7986913385))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 963865983540903982) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1130534362313244752) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 118761215098948) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 11677958190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 891797947766325260) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 936849886958714892) (lf 7047028777) (lf 7047028777))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 918820090991149084) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 1657385143260282928) (lf 972868789983297572) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675913) (lf 95660598951971) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 900819985864507432) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 138002669437008) (lf 614427) (lf 614427)) (node (lf 2089087) (lf 891813893100847152) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 139648916504700) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559225) (lf 7896125303430559924288) (lf 12953559225) (lf 12953559225)) (node (lf 1843417) (lf 1099005862830047336) (lf 1843417) (lf 1843417)) (node (lf 3326245) (lf 8707908152260916215888) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 100066161770526) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 698134917183275016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 7674584199774221926408) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 139650191573046) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 792718756098211854) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 828759097989267470) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5704491029) (lf 13423370312) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 954848891231698972) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 1098968479434702884) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 134706416615604) (lf 891802890871013412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14832345229) (lf 963864889196724268) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 1144031961552699432) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 138004547862596) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 9003083061446384140336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 13690830888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 1130512367248523272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 936849886690279432) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474035109892) (lf 3252619) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362477615) (lf 13690847308) (lf 4362477615) (lf 4362477615)) (node (lf 43435743043599) (lf 792718756500865044) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 1098979474081218580) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087519248516) (lf 1335420) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 7379517371482252951582) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1130533259983028262) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 9002947946860493013028) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12886196380) (lf 1144014371850010678) (lf 12886196380) (lf 12886196380)) (node (lf 4228309039) (lf 7527082325669036064814) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1130534361642156102) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 134154915610740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 698139315498287116) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1108004264716713992) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 14362312790) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 738675561106538518) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7449976937) (lf 1044936278686892054) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 118208171532435) (lf 118208171532435)) (node (lf 12886417588) (lf 94563234840616) (lf 12886417588) (lf 12886417588)) (node (lf 123159866687688) (lf 1130533260654116912) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 118759605190694) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 112163273277516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1130538760359821392) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473693) (lf 129756868476996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 109963242962996) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 118757658820620) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 972891878117212172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95668115988614) (lf 1335336) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322573477) (lf 774704906136551452) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 792723704772952100) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 828759099465662500) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 112155286634531) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 109956397858856) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 138004280049768) (lf 2056413) (lf 2056413)) (node (lf 17114783983) (lf 1071957878195994672) (lf 17114783983) (lf 17114783983))) (node (node (lf 88859811120685952352403462) (lf 95667980976156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 9371900862525073948744) (lf 12953526449) (lf 12953526449)) (node (lf 843811) (lf 1071986464089030764) (lf 843811) (lf 843811)) (node (lf 3260711) (lf 1062977069904658536) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331913224) (lf 10603839518) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 47834057990151) (lf 1130484879457419272) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 6494001586253917896712) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 116561118134336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298815690) (lf 1130512367651176462) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8389500973) (lf 9076861011850404134926) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840616371454885892) (lf 639043) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512784544503578646) (lf 86866653413406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426781003847) (lf 1130500274633703462) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1071946878650187812) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 95662746656814) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 783720898397323308) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 138005084799044) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 127555697705028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 15033172008) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 138003205914632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1071957875511640072) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3424633) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477609) (lf 13691224140) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 891797948303196180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 6493992586751244533782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080563207) (lf 17046683715) (lf 2080563207) (lf 2080563207)) (node (lf 135801968320663) (lf 900806792127774750) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 101166882185264) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 1071975469576732708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033958558) (lf 963875879145463872) (lf 15033958558) (lf 15033958558)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1130538759688732742) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 1099005864776204392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 100067235512366) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668971721) (lf 1130493675819008012) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 6493992581253686394892) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 3408255) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308920467) (lf 17046683772) (lf 16308920467) (lf 16308920467)) (node (lf 14027423944) (lf 85222218039318) (lf 14027423944) (lf 14027423944)) (node (lf 7449944113) (lf 9076843001849941131286) (lf 7449944113) (lf 7449944113))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 918829986595848232) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1130537658700693552) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1098979475289178150) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 117653516173347) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 7896125296833490157620) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556802128) (lf 138004548747372) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408159) (lf 1044953874094161990) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751537159) (lf 3359067) (lf 2751537159) (lf 2751537159)) (node (lf 61026049777679) (lf 117659824472116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 1062934733606715404) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 6051207674188580175886) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 13087637548) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 7822203199355556839452) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 891802890870751259) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 8560081973902582349860) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286299) (lf 13087244328) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 109959484866600) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 138004682702958) (lf 2056415) (lf 2056415)) (node (lf 140204310388959) (lf 972891880533131312) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 127005875298439) (lf 109961632350236) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 963882476215320652) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1108015258624950299) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 1108019663248212084) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 10604216350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 747682759421771784) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 139650862661696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 7305649324896429572116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 891803996086911014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523800631) (lf 8707755005684329529380) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095703) (lf 864790088998453300) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 810742499248603180) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 118760544862278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 118756383162376) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995961004) (lf 15033172046) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 118757658886164) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 972867689532129302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 9371846796239801221150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1130512369932877872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 9076861023945032040484) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9371846805035894243374) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 1130531063778312272) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 1108015263054217324) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 11677581358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766045382) (lf 101165472776204) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 860261) (lf 972867688861040652) (lf 860261) (lf 860261))) (node (node (lf 9961593105863866925062) (lf 112163272884259) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 7822131141761518780444) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1044920335768289302) (lf 1728595) (lf 1728595)) (node (lf 7315529777) (lf 828753601907441700) (lf 7315529777) (lf 7315529777))) (node (node (lf 963870386419851410) (lf 107212987547678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 900818886352863272) (lf 417835) (lf 417835)) (node (lf 778267) (lf 16845832260) (lf 778267) (lf 778267)) (node (lf 14020088513050675347516) (lf 1044953871946678310) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026915284114751620) (lf 1008922877850550356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 8265042165009354391606) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1062977065811017832) (lf 15101305049) (lf 15101305049)) (node (lf 3178789) (lf 1062968273274765392) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9195012228) (lf 3490139) (lf 9195012228) (lf 9195012228)) (node (lf 97318524510375) (lf 105565330604086) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 1098963530625744908) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 738668408778031118) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 7379517370382741323804) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 936838892849070116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 101166076166180) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 963882476215304232) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 138001997414468) (lf 1728667) (lf 1728667)) (node (lf 2080960) (lf 1044953872617766960) (lf 2080960) (lf 2080960))) (node (node (lf 1035927981061849222) (lf 117658213859356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 963882478765523020) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1099009161364930670) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 9076897092324469669996) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c20d434191021eaa19fc33f06de0d028bfc6290cdd45f6029808b000d45be0de916ea2f706f413681eb01b645e63f69177915e1eea8bac52f085945ce006800902b545c6004815ca2df18ec02c81ec884f0ffc213436788ba0212186c06b08550c261868367061141ee038907a8e2b14b42134163807601fc00980c882bf058c00a815e8e23070c02181da8d571c542fc87108d4f1aac2fb86a6a2db13442cf84a08ffb229c3fe516b812a03128b4c6f10e1d459e0a680ff06160d228b2c3c30671458e3078022a2c303ec0ae515f9f463e9c3678fa4a2bb3f847ee86cf1fbd073e0dd80310476073a8adc6f122a5456607d812ca2af025406447438eae1e0239fc73f0c021d0a7becf7b1efa1b3c7bc42018cae0802246c3bd0919209e1b18837104d455618b88d9102f22e440b51538c9e1dbc39e5151812a031a8a7c17d02ee031a8a6c4e90df122ae46188aaa29702540745149838e088c011512b80a244aa8a3c26b0d8d451600b8610a28719148a0c3f9083144fe14587750d8944f61fc805d083522b644f88aca2770b341c1513986d60df412f5137838a194c30851358d921e92293c1010a4e13ca899c65300c607f2898c26d14bd44be8978a7b0dfe29d2897c7010e062b223f0c07d0fc244b646187a6901722bc4055127a22a449c03e512b87f21064894c07d1086449e46087a4a19b005486651258e8e373a891c221053144862538aa2a23f131c518511d8dfe333288dc4fd2233232c433c8b910cd22863a788a0a22f18443ac86f30b0944561fc81bd0fd2210c0f687230835444e323866aa22306ec83881d2a21f152c3c348c787520f4a3ccc8c70f32443644285d0a217232c45bc7490f371e6c45b51098b1a1d72883c3f7081544164608842a20715c42c184988f2f1e5c42051018376073a3afc74f0ebd43fe0308080a1fb0a6436350fb8e9e0e4c3af50f98c8e19a287bc3f70c2e10fc20550f58d8e08841c150f3848e0e0a067c0fb0251032e065800b019d43c62d18498a1df05cc1d88139033143b60b983b501b2066a861c3a9218543ae1cb869b0ec5155e445888d1065123611082bb053d12262448557091943a62cb869511411e3e28f90750fb104ae095800d025d00060028001090202ba043c1c3007e18c417d81e0810b021c00480848f1b001c3c7878ca1cf1a0423b442f80de10ba872c5d30eda438e4698882a1c322e43e150cb8bca14bc865442f87fe14dc32a842ea1bf0f2c3bc50dd8c5619b286dc619039d43660e290d8a1570ffc85550d9865207fa86bc5070a994356296842ca1a7071432681fca1a318a433550cf833a0574866c01b01d1432e225854ea1930b541c150c78b461272862c2cd0675430e1c683d6a183179c0db50bf81f6058285ec3f30bd206da3bcc7570ef142ee27385848f7b230c3de50b99952329c2c250b7910220fa85ac15b0036039a859c8c30fc142c63788740a15f1134856c64b215142ae297844b0859428e07e8382a0ef067485147e78f2e1f9a050c17d014109fe142827f07051f5683b87d488530ffc21450a987fe10aa853c659053542761ff909ca12342443ea50a58d5a0a7a3edc79d0fb51d763a7875ca14703a400d815aa14319ec361509f8eae080432986570ef1427632c842aa137195c0ff5099838a080284bc0ff02b5425607d815aa12705fc0dc509191aa220a847c1210236008a846c5a30a15422e1ff842ea11341e42e9508787fe19642175085838a196410050838b3e134424c508189ce144283fc83d0f6722bc3d9485991aa2162408c59f09311e863d08810a0fb230c41d507b8cb207fa435c8d510d5216e3e588848f3b1e7442d47fb91921fea83cd017110941de46a88c490e7223443950758f3621ba839c873111a206a838c83f11021f92837c39d209941b60bc817d01d141ae1578a5aa0d31c041c98760a0cf19ec3515065901e22e4465506384420a6a339c6490cd119c633885f50ce5418630086070d85417e2fa85f70d8541763cf88cea0b7028c344904ca0b3193c39e505787722cba452c79d114940c61ca9030a0ab234c46250538ea216e43588768a08b0e44822505186860ddc151504f838e07241c1504d84420992805c7510d62402a825c4750b09412633186e891231d3c4485047801603a23d1c7a310260c5a822c74f0b361c043b0501f874e407a821d02507a9410641687cb91921f2a81fd02507a540f61d0825e901b2324406503b8802100c2c2503989c213fa81bc4e10a3d40d6173902ca067041c37d850ca063166c34b8762a05f0b348164b03871a0e2c581502d84420e841c1502b82e2166c0c25029856a2912813c74f0e020f4c3af9025a02e20b2811caa301b2284a810c7a310d6147a80fc2c9062d22462cd87608d971f7c364c8c10fd103be36485ff0d9503b6076801301dd20d63d08834900f1e84403478b8f1622442f94803914e200a80ec3cb077a1dfa3ffc8d50ffd406e07d8022a033139c28648a18dce1d8c45090179192231a80ac82b202723543ea501191b61f7644687dc91a72354469500f81460992806c3a104c1402e1d685b90eda40261eb87d191a62354415479f8f3e1f421edc4c70b5a174a1ecc3db06a20f62803c1730b620eac0cc5005855e1ad437445d788e6125a2eac5d70aa61752801c3a707b14006343837d0b09) (ReplayFast.packedGroup 6 0x6f41fc8049240e082477983ed069e0d34174830f0502106c42588810fe207bc13582c285033c0c1f6834d069e3c646808cff0a363cc41938280a40f01f432283f90f5a1eac4148881109a1fc420d813f23810c860de830f06420d140f7826b05790a0616180e5050206bc1d18382a40b1bc439d46758c5219d478843359c1e0cd47934527896a47d4901433580d23a0c0368ebd1e06193478c8049002e002400a91af02ce3a848cf92051e5e0fe4187832b1e62460437788450e5a230c3b3883b066a04b41a28526a40b0fe46808cff06960d340fd82e905ea0ef4135838305223cb425a9203108a211c46188af10761eec19a80df0252022c0c48e5ca377189c8eb4335866a46ea901c63f096a4502900c6070d8d47fe01e8080a3fb0ffc32584550855144e0e2907a8a1f143c2b5851280f301e47078f2923f7021422e8f26a3f300f403f51f7a28247d606f91f3a2ee211a8f8c66b23df17dc36351ed8af615d429c51eb807601fa8f4c03b01010cd628383351e21479e17a834ea3cb14c4196815ea3c70bf42838712a3c30cb41a651db87da477c0c481af069e0d341e282f505d20e0a8e2c189018d0c86190832704a9470e0c481aea2eb192c1ff845122e9466e0ce80e8a3330a1c86951478c061814011513f87f20c4c8c091c121e7466442550d5833a452a299c5330b0919d627d8f2e84af0ffc324845121a904d60c48041018d01e6794807904ae43cc772867523b2180479382091de63c0c33886131e22188409a8f2ea24f0a04123809b045504d61f78134a21f0c3c8cd50f38c26473219ac6211e5d095e33a91db04ad0cc619883350705095e2f58f1900a2095c8ec86759e56187478842578c9a19247728f31235e449a03ccf290cea01e431382570c9619aa12bc079025e3c648ec85ff0c9a3b9412b8f26916306f418781ef04d617661f682c284af08247798f0323363c448d781bd1e62190c02883f90c4e340467f830f0bb209ac1e181ef0fd61fcc461882910762134205918108f23af4352831f04ae43ca449c8c3112617ca396c64307f2460428d884b0e5a220445845d99a0233fc1f782bf069e095c12382cd21820e0a293c5e70f0904d6887870c825f189c8d940799e4e471c78c80511e563c0c0978ee504123bcc09a807923363c9c79586471e5a19dc3248f310c8a06f41fc830f0a4e211442588c31102224c41d87f10be607bc1358f11081a13d48e283450585149e32386490bfe180c300864507f2106c28a8f111e5a450c79891811d7a0c3c3388645037a0fe4293883f11021fc435a81ee8a4f340467f91c30816152c2ec85df08f2121429385851cba026423b41359e5604bc77282091de6466c79591af025e3b9432281bd00a20fe418781351e6219ac2fd85fd0bee18a47888f2f0dde44fc41f8881112a1fc42f981ef0cee451a89fcf311e5e1bbc1878ee50c8a06f41fc8f2b0816103424284fb1cba3a8489f85f31126230c3f591e103de451e8a38f2ca27f3cac6808cff0cee3cb4020913f07de0d3c16682f506860e0c07d80970045478632281bd0fd607bc13582771d0645f604a80ea826b0c3c8d78645037a01441fc8d0119fe0cb419083271d7a059c75083ed069e0bd41c191df1cba3c44242840b107e20e444088c10fe21e2442181ef083609ac09a800722fa02240758e82a3bf01040c48097048a03128eec189025104be02883f9038a193486c81ff03fa3af419583231e62460442288c310760fe48d781671d4246ec7888d0119fe102c23c84851cba01040c4812f025240bc00d80cc8d730fcc0db46759e5219d435c91db8c964766313866aa3af19ec35251d5865607fa8e9c3f7005a10328e8c67b0d8d1ae679486751e32473c77291af0d7146ce324866a8d7319140de8051236607ac13583f900fa44ac3d387ad0f4a230c41488c11126213488a8f310c9246dc30386ed0be61ae43638f2ca36701443f4d1b30fd1473e31391cd8c9a19aa2a0c5410d41472e29890be8ceb3ca433a91c71e4d47261148382a25b44b441d51c78c960ffc228842aa38b1bb43778f2f0c521c4a33acf2b1e5219d478c51c3a37615328e0c1bd0c8a07b28dfc64d21b146ae3b78f2c8ceb01448d7807d0f5a20a442683f90cea3b948d58f3123023af432690d91e0546f68d291bb89ea103478851ab8cea3b948d5832b1e0546ae3268729838a07fa33ac051235e01f48d58f310c8a06f41fc87a70f5a1eac46188291102224c42687f1083607b40f5872904d617cc33a86771e5a46c632386c6a35719140de805123621eac8d58881061e1fc40f651ab8c9246aa8dcc26d03d546de1fc81bd0c8a07b420d830f0a2a1d028dac26b01e146ae32281bd07f21e9c3d687ab118620a44408893109a1fc420d81eb0a2a09ac8d58740a36723043d291b180fa46be0168f10a35b212c8cc81eaa357181c37686c70be619dc79651a9861e0d328d3c1671d4146962f3854c84ab09541228382a347179c2a751a1a0fa21128cfc009002a467628382fd0259466e1f6834ca33322043f850c1878a43028cbc1bd03da461c0f5830f1e6209ac8cac64f0ede454c30386c4a32700b4205519184de07aa8c7c6a30a83181c386453f8a7e15cc2a0518d80e242728c5c4e70a794626020818922a1461e189916ea30b0fb40d751838056009c72e51818c86)) (q (ReplayFast.packedGroup 6 0x449e3b7873ea19f0fbc1a7509b850a00f403c806101f6467479787471e620cb48e5504788ea127272ec0790c2e3c42707c05f01012c5e03f800b01d521be327920a89f30a1427bc161001a01fa20cc03707f21fac3f988c3105220ec426840b081a106c20c84f909ee16cc236856910de147a19bc1c5066e426a421c061219d1eee823807e850b383c781828500a2478478c43e788d242a2142ce0f00f2210c78183e71de633fc680820d1dca0a14038865916d20f948c88ebd02ce479c75042859c1e01e44218f03050a3a841068ee507ce3bcc1f691831e62478c78142859c1e01e478c863907f210f489385150836211c45787bb1086083477281c51e060f9c7798d0119fe2c5c75e832900da43640fc865304d60a141438f2d1d0612d407080df032a022404583ed22e6425c72e834704fe09541d180c4a24f01e47078f19087a210c1068ee5038a3c0c1f38ef3224e0ca403681ff03f2194c14391931e5a3a0c42384b5115e1eec1f38ef300f2383c421820d1dca01b40e28f03065207e41438e83232f09ac0af819501c1449e79380791c1e210c1068ee5224e3af458b8ea11e060f9c779919f1e5e0fb4915918386560d328b3c1c50656195c0fd51279d7a3c6403c8e0f087a210c781820d1dca2194798851b0cb6118c55350bf8266037283dc09b01d52da60e281ff03fa0c7413f4b1782ce383a432c1c523a9210e7078079048a110c788483f8a5e468a38ac6550e291e5e03890a88a5723244324245848a3c9a174c18907e606e2122c0791c1e0ba4122852d1e6214bc75e8f030e8e3cbc0b38ea10a0e0bf435542e9848a383c78191e1048a0ba475e806f1e060f9c7798e0f00f214ac79886370e8e3cbc1f7921d1dca06f48d28ea1107e00a43288f2d0bce433c2a68e8309ea09dc78881eb07ee185c3f98797081920fe1748ebd048a01bc845452b848a0ba475e806f1e060f9c779865523ca0cb485890bf02c20fbc1a491670bce0e8c0dc42eb87ee1032174c2e91e62383c03c87471e5e059c8d28ea085d30ba47728e0f048a195403c8f1107ee185c01680790c7606f48de883f110222543f881eb22de0c3c39f87410ede1bb479686af0be50ba67078f03048a0f9c7798d0119fe0714038865920f607f40b3832b063a09fc7508f310316487c17a812a83db06f40f642459c1e3c640288f0300f218e41fc92290a2a106c42188c10f4a212c44087f107ce3bcc6808cff05d214c479887471e5e0fbc90e8ee5037a07b40f5830f04d60d2417b82eb0bce06dc0cf83832306091416042e99c1e3c0c03c83e71de63af41748f310e8e3cbc1f7834f05fa469a174cebd1c1e3c640288f0300f218e41fc92290a2a106c42588810fe20f9c7798d0119fe14ac58b8ee5037a07b418781671d420fb41a482e905ea179c8cb87851e5a1dc48d686cf209e0e0c7418f2b0cfe449a58bcebd1e320f9c7798cff038a0cac32b81ff03f601a414282891d06069479684b516d204e458b521d86520d328d6c1bd240609dc8d6521b8c9e4742905c76f0e75460e8c1807c840301b40e283370401464e14382891d06480c7965191838a48ca3d5c1bd23210f9e90d8f271c1e3c0c1f3852d0a5e3cc475e816723c63a821f3cf2707ce10c48d143e7a4363c9c70787ab1d420f9c297920a87cf383c90d87ab1d423c0c8f0802900f208540b38ebd07ce3cc48c9807ca3c3013c91a81c51dc9464e8c987a687cf01bc32a91e1065a0f9c1a58161216203fc185486f90de22e443d47aba4363c9c78187ab0a5a486679891e380f21d1c79782fd235f0fc41a747ab9e4e3c0c90d8e0f00f208543d58ebd00de03ec0b0830f06520cb47728f31037a18ec02781ed0fd6464e461883b00f24864788847907ee185c8c947ab80f201349108ee50f5618042fa865523c6487479847ab80f208548d7807d00f218ec3d588810fe248bc9165235809e01347728ebd24670ca483d52318c7646e28d2c507234948be035908aa437486c793522da3723a0a915c7471e61486e03c8f191c1e014432d84632435475632b91d4a45301e432d84632345489e03c86dd0dae3cac79692258cf61dbc36152238cfa1612910c071210d487e03c8507243b1d1c797521ba34646bc03c8f190c720fe421e85150836210c46087a5042a01f290cc0790e8e1b7436b8f2f1e563cb490bc62d0a6b19ec35045338a6a14ca90ac7f30be620a444b517580de45d2909c64b08570ffc215453787fe01bc29b842c885710c421550e58b5e4392908c3cf035d483e218866e9e5306540ae47b791821eda03ccf2900f248362188670a16b06f48e081eb061e09ac85a520b82ce3af2904c19d02b9207e005919a8fd3235440f836280f33ca43f48078a3f70fb416247e99e4e19d6228867080f33ca48fd8078866b0fc41a642818bfe19aa03ccf291c1e46bc03c8f03066a3b9478c864505021fa477980671d0606f40248d0119fe0fb41a7834d059a0c3c192867505ea0e0c90481ef0fe620a442692031e5a0a0c16152099e5209ac13b8f2d0c8e1a0c36346758c8a06f41fc8ea1241207bc3f587f3118620a441d884d24063cb4323866b0c263c4433a840ca41309ac13b8f2d0c8e19ac15f8629240f0e8418547e980ce3a0c02482090fd246e60de820923710a067078ebd1e06059c75091af066a01cc78c8ee50c8a) (ReplayFast.packedGroup 6 0x430612c8f089e531edc3c480dd01e63ca2842c59d0a153bf602a90849de3014c2188ef1094e225445c90c11dfa46dc77c4efd80aa3c948428efca373062409551b7861e449a875c59f092d3bae255908b0ca23baa064c47908fe032412c8f349cb3022c01990ea881b103406f47bf9e0e39643df8efea35b047408250ab806642aa8d5c88d1d19466631082ea965f04fc09d8b2e9d6b3aec2538eb4a31f09b40f54007800e037a8c1c63b0c8a3c7284fc2cd06093ce613690009097212c20ec13b08393ade28d8f389d6b3ad402a8ebb1d823adc105909ea3030b3c082517b8c9248128bccf071dbe082c77750eba1d642aa8a6c5eb220d001e8bb8006a28700cc31c90ab2342106a89fc50b0af612623dfc033215618e43df513380c63cba88ac0332156133c42f883ca0a301942144cfb8b920692050c475014133de67c8cfd0b0912a61e1905089471204883440d8f7245dc83e8847220e17ac8a04183835227da0c0c1090f19000625384a309523c7467b8cfb1cb63c3c74f8ee301160fdc85581bd00aa20e441e87890f6e1ecc07c80f70002036c0c1818104e609d420650ed8dc21b5473d8f2f1d1543ae3c4883884d309a406e50e980ae3c0c423917701ba0384045826d1cad439e72a84811dc1436e8098198a1b30154136863b03d5430668090f31d4142ae24090f6a13f19141368f319e62340284dc02f0f194216781864504da3cc283bd06110dd41a632390a0a063129c2528e8aa003037c8bc81ea9e6321343f981ea9e5f0a24796c65303f93cae77886e11e393c9e187815e885b196421648d580ba46da464c05f2151230e02a917a91831d3c874432780820c9a45cc63f23591cb602d872c915f019c83b48a7838a427a44ec75b2001226e02f807e9133012c9184897809e46e244ac05d227d22361fc918091171d1c7d448818376436a43fc74f21d506160b88184833705cc0cd47658e9e1d920e9c1bb03a507460dd81d0830f05c40c3440787ee101a204c3f70811103e1fb840e833305cc0cc419782e6065a0f7c1bd03dd07a60de81e888370fe420d41eb837a07aa3b5c7510ed51da63a8876890fb1d3c81848378e9e41a23b0c74f0ec110761fc841c8ec71d3c3b1476d8ea21db240ec83710391f4e41b87d28f8f20dc3e34821911a208242bc88d111520a644688568f8b22343e2479590521e523d6c8290f591e4e44087929097220442547b591021ed243dc8a710f521564538854909f229c427480f9172203a3fac8b90fe921e646488788fef23243fb479191921e42429c8c910a519e646a867890472354411481391aa204a42fc8af10bd1ec646187b089cb2304272478991821e2233cc8990cf121ee44e867890f3226c33c45f3912e17ca43bc8950be515a643d856890c321f42b4482390ee15a2410c87f0ad11fde43c856889cb2184272436390460d8a3c8c82106c5087e3fb821e800f1e4400347898f12001a3c9c793000d1e563ca80069e3318b48c74f118c0e1a8a781c64500ba129c8a04ef38ca2109a772c05724053af603091ea9d4301748e0430d87fe0c32741c1c5226539763ac914c839f187c0e74d0180ba450a67fc40121cd227e2dd90ec912301b486c484980de42aa41fc64d21b904160bd81048df31d6437c422b838e08aa0fec1c503f907ee0e281fa88ef100423b419382ee064a0f0c1c303c107760e181dc83bf070c0ef41f9838a07e2343c75b0d0d10b61ff842c85b3072416c44f3880613ca0edc1c303b506960bc81a490770e64448433780da0cda29bc6550a6d209603691be89f301a48cc428580e2421203cc05700ba39e202cc4f91e3201e4142805900c2015c741881f00fd1f0e273853889f30a1402c8f2708a620fa134c7b71071098e131836904d10166142805900c63c9c3e184f900f11f0e1428f2700b2018c75e805b1e3213e632c84532151016675e8ee500b23c9a206c56906c6209443f4059850a016403c8453010a0a12205c06521510c9e0c48127003603120ffc6512151052e032909c80f301e478c91cb1e4e3c0c0a581ff1de60fbc1a7834d063e0c946808cff234d07fe0a58f0321363a8472e80791e3218e41fc83271e621d1c7978f11006e07fc772820b0dae445479688c11072102c36e8479242e3caa0ffc14b1e06426c750828500f21d1c7978f11006e39740308f1907f2071427c8329108a07fc46186010bea20ec20684f50e190c9e781814b00f214c4196873f0dae46aa0a5c0791e32472c7938f0323063bcc1f6834d069e0b340a5832721820d0a3dfd1a122810c9e67f8d011e06460c77983ed069e0d341668327234d052e75e87c31d423c0c14291831de60fb41a6830f1e4e03d478c84f923262124798889f0a361efc0a585e72379460e75e87c31d423c9c78180f51e320a148c18ee509f2464c4248f31113e146c3df85e707e20d34187814b237b06540db47c39e4e46f477982851e06041c03a83ed02da1f0c45c882f110e17541ec85e715354756031807ea37b3c6403c91bd239710d478851bd9d7a46f477291839e3201e4105913f23063cc28decf03050a464c90c51a7858640b416251a580c201fa8cfc2c5205f0f0c8174825911a209227cc28523263cc403180791e3218e41fc841b2302145475e832909f1464e0318864a30701e436b8f2d0c9e489a3f9c8290fe5))) (q (q (ReplayFast.packedGroup 6 0x3f42743cff51d0b11640424e8381923d8c03191ea8297052c2278084829703247b191331ffa3fb40a584550daa3fea064c0c91fe93a0612881de9cfb01948fe4e79910239e47df40c99cf6397c74b80c91d660214229845908ba3f447ed8fed1ff600dc781884520fa42cc87b90ab08f239cc73e81629cff074479f4e7d845a094479f8207110139ee2188084819303247ed80651fea114c8ff40c9807a47547b180851fea3f4422e8ffb08b23fb472f8e9700ae18e421884a72282211483e90ab1ce600f47df80c9040e3cfc12882f903b5032602b8639228221343f980c89cbf3fd4042845d08b23fec72f8fec9cf30fbc11682c489bb178c26e4e638076226a72fc6d50dc23ff47c6828d0bb23efa72cc481145d395e01f807e894318ec10681ea85bb1e9c3d290b30d92074488081eb03da0e3c16e821b075e1e4440a83168937126c2b684a09cab1dbc83b47bf8c8a017413784a51e61103614b865321310cd614b8f2c815f3adc75f405585b604aa000c055000201640428e8508ba3a1c03190ec80ab0004057806323d619340fe826b010a1174218805900aa129c02b8f131cbe022c24080330819015605780850cb60152057c00100c6021421880591cb2129c02b87bf232602bc79e86432282211c8bb8e551d82146c55e40af80b239642538057010a10c431c9141108e217c8bb88450f62000403191eb0daa395c7978335015e3c5a72bc6e11cc6395c741808b04d6037a126c24d0cfe038273bc5d10fee221273ac0571dca09c48fa4e638dc21b5477c47bf9cb2015c02c84a70002018c042843123d61efa730c2cd06053966000808500b2396422980551e56018c79786d51e41396600080631cb2021272dc2290c213966843845e9cab0ca48cb81f891630ca40af440784e2297a1f4c5ff0d410cd60318f2f23d6398a190c3e9069d03ce34180e1812e08aa02ac055080e3c7202ac45308aa3cca000c05500b2000473d86e10dbe1b647438e8904d23a2a02ac001010a016402a8edd1dce1174458405580aa015c042843100b23c0c42687f30c8a03cc13681ef061e129c42391770642038409c83351d7103ce000808501e6117477a4e5382661e32079c0850862015402c8f03109a1fcc42391770c8a015c2538411000203cc13680e103de0c8409c8eb481e70004042843100aa016477b841101e63ad43318ef099fb172c0db40f39e0621140de8057094e0fe40308ebd21d2395c0ca808b22c2057474d80f321350c8619080e080ab0004042805900aa3b74771845511631b8477440558002021402c805511623caa645c61d011600cc11a80b120fe441a458c085080f117478d405580aa114c22a806523d6397c7998ef51e4a022c31d820b1e710c860ca8f2703dd09a632391d8800302142188059000232246458e7919fa3a0403c86451d0a11747438e7f1cfa0fb41a7834d1caa39dc2038269206222c48ed8e75006e43dc41c86c9220a0c848d548b19cee322c6448e532286146c4588e8c880f12042038e529cab0fb41a6834f059a322c6448325234d33f62298e8491630fbc2ec9127233e0d3a134ce7d1a0221343f98268880f11e423f816304b23a22134c6630193443c0f64001810a000422e8ee7010a000422a845d0862016402a8f1b1e26129c7818845108e41f43d8917710be02bc72f803b23d6004c00a80c904d247847514269a0fa00dc883861d1e6a09648fd8f048003021421880590002129c02b82691dd218e48a08845108e41f43d8917710be3b9c7708617015e39542f382e90a9a3a6427a803705d509a602b8059094e02142188f03108a211c83e87b122ee217c1348f331e2a02bc730803b23d6004c00a91bf1e7609640b180c508f206247528037081213d42a681ad058909a62188059080e0fb402b8f03109a1fcc3228268880f10c4781884520fa015c25387bf1dfe00ec8f58617002a22c487b8407006e13d48ee8e9c916311e423f90c102c509a6458834c80030164042843100023ba477180651dd5000602c8085000209a478e84531e6509a6787805504d23c942298cf919fa3aec78083ed23523c7c74f91db1cb6396409990e69e3f18ec1fb8055037a03d401b8e591cb63c7c87b88390d921e2406a81ee9e4b3c6c0328f3684d33c3c792845319f233f475d8f0107da46a47948e9f23b609a472d4f298c76015407a80371cb2396c78f90f710721b2433181ec9e4b3afc78d806523d609a472f40019d7a0002791c47f21ed00060008ee308a63b9a000cf0f07ee01840de805523c6114c78e8e5b2306022c0198f291cb2424c079800102c23c0401e832d233a3c943a38f22a3c701540de8f331cbe3c6c79b8f289e1f3c4c2298f0ea3c3062409480c509ea0964203861d1e69472e3149112a3830f1c1c151bf88fe1874203910709ea00dc8ee8ea4815f022c019848101ba02bc267819502fe46f62e581b0a22b0fcc16250e7811642ac0198481107220f43db87b301b602c4135822d057909a602a82690266396278fc47908fe058c12c8f1e9cb30fdc02a81bd1cb109a604582692155424e02a81bd032a03640ae815f01e60c3c3c987f103dd3bae7758ee123d63954873808b215600cc88a883d0b961ecc05783f3212544567708e5521ce44528dbc65121153cde255908b0ca23cda794c3f7011642ac0198f291071) (ReplayFast.packedGroup 6 0x3fec25886d71f19067e0cf8eb305d23f6c035914b05ff032472881671de1067e17f819f1f190bfe7fe80890dae3fea0cfcdfd1bf209440c491df064e0bfc1768f1307063b641f0819f035d12c60648e510096010c0448ffb1ffa1e9436484b11ec609dc250481f8192426c72844ad85f2049a174c2e9004a010c7e88f3f1ffa02247fd86170daa3fb425690b7220e3fd423c85e509b112b60448ffb1ffa1b5c7c6827f0fca39e2174c2e9095912c66fe8df904b7096c7df44ad9ffa3a5c25a827f14610c9630b90be85d30324728909b1fa2032472880511ffa02247fd86351fea12b441c91052282129419286d71fda3acc7c685e505d112b604a80891ff6185c8838479238a3acc192c0891ff603247288ffd02ce3b640ce86d70daa3e3485e8fec811303247288f3d1fb63b8c7e88ffd1e7a3f6c31f80c91ca2014404483251f1a09fc6fb8dfb005a44ac03e84ad096212943d387a520fa42cc36491050f56106c7b1881f1e7e189401890bf85d6441c2c884e109162154430481f80d203247288dfd1bf23a0c0228eb307ba01a46fe8df9103e3a0a84dc02d1fa11eae32087aa9e7b0c947c68ffd01123bfc36c8fec9e7306248b54089864a3e347fe80c91ca23a5c02582711f7e3ce436491050f6e3cb47b1864d2136037c044808b1ce63cf47ed80710a2607f4191829f044242fc0c48041018942fe74b8fbf019239447fe83251f1a3ce43648f2d1ec62094792509b895612d47f68fdb00e242ba79ccfbf20fe032472883251f1a012c13f8ffd0f4a1f7c03e90991ce6022c84d8eb31d32059c7ed8ed90c7e12d44128f391ec5426e84c8e73086203247288fd1088210dc7f68fdb1fea17942a885071ffe188401890ad1e7e002483b5099a0fe3bac7ed8e991d66010483b8f3f1fa23bac7ed8e991d6618940e8910105b6424e1168326a0ff03247288025005600a479f8eb320ef18ac818c2f903c13cf67758ee49e5b190444b4f2188f23c7631291069dff192c78e4ef98c82009c77f43258ce23c8479f83251e5a3fb2192c431019239441928e73004e3be413f807d0f4e41f479dcfd11e6b18942514f2d8862113479a8fda9e43032472883251ce609fc7fe920d1e6e18cc3258fdb1e5a3c847f64f378c5619aa79acffd0c7e032472883251ce6009c77c827f00fa44ac3d284b50d923a5c27c8f630d6a07aa798c63f1e5b009c252912a8d0f11cc3434f2b859a0cf277cc0c91ca2013c0258f6309f23a5a192c3251f7d3bc60ce8ed8864b0fb41928ef91ec50c960648e51241a0b141288f3f005609fc7fe8dfd1bf23ca474b80951de23b640ce8067069a0d3c0738325063e40b2794c641009e3bfe13b8ec180fa2da689a81ea84ff3ff40648e5104fe3b047fd920d16d239cc0218f3f040a083c77f4b699d823fec0648e5116d23e34104820f1ec63efc79f8825008a3c9675f8ed896d33b047fd8025001203247288b691ec6081479f8fbf008a3f447598e991fb63c847f684a509023404422907d07da10241a784fb05f63ffa790cff51e3f115c3384f1d889a0c3278ac64b08a219ba74cc0c91ca2059c76c91751fe92da632680c91ca237f46fc8e991db2059c7df8eb316d20fb48f34ec180120324728820d042a084c7b18fbf1f1a3cfc02280431fa23acc73984431d823f6c0288f151db20ca40fc826b050e3a5c04585269e2b03240b38e509d8303247288fbf041a3d8c8c883dd82ce3b6213fcffd019239446fe8df91d8239cc13f83dd1e7e48347fd820d042a10f47b18fbf1f1a3c547ed4f178c9a19ba1eec0c91ca210c410982051ff63d8c7758fdb00e242b213fc0c91ca2009c6fe8df900ee09fc7fd83dd1e7e06ec102820f1ec63e347df864d09f2209474b8ed90116059c75983ed1fa20d3c1fb82f516d201c47ed84b51dca2114423878d22ee42fa1eec0c91ca237f46fc862b03c2077c1d08f131db23c5c7b182091f7e3e3412183dc9e2f01b474143dd9e263b646fe8df905ce0e0c1ee832506993c4e0648e5102ce3efc17c8eb284ff032472880271bfa37e4106821504263d8c7df8f8d1e7e09fc00a807100da01a47ed8ed91d2e059c0458ee51d66211417c87b103b6049c116817f015909fe7898b690bea07840ef82e7048609fc1c1832303f13c56038865916d23c4e12782f303b53c3e32c81fc9e0307840ef82f304860e0a760c0c91ca23b0479f8213040a083c7fd8eff9ec63e347df8ef9904a3b64778c0c91ca237f46fc816723b63aca775c0c91ca23b8e21b8fd09dc304e45424ec1819239447df8ec11ec608341048f8d1ff6094474e4ec1819239446fe8df904b63b047c6425b84b609440ef87110bea17dc1738b6904fe004c0fd822b06460e0a760c2151ff618ac41281e11db20be475fc1671d65096e179825a9d0f1e243d7c7af016103267fa80c91f1a021422c845d1d0d3aee2198efc806300c411891009d73117401f90fe9d6f178c26d4eb58c620782752c5f521513a8e2fa81de9d3f0e848264e9d8c56077a74dc6171fa13a664128fbe84b7096c0ed4e8d807e0202745c625220241c41754e879ff61b847f64e838c9a18ac72fc72903fa078481781de82972a9c09d8a12819339ec0648f6322663ff40318e5f1d2e052c7ed80571dca12d4422884720fa45dc7418e7301163a1c7f680df04d6434c7fd8e89a156)) (q (ReplayFast.packedGroup 6 0x394404480d504b63d8c027824f03223cfc015807d0f4a1b2419082ff04d612847fd84511fe90c867ed83210112035412d8f630c8a09d40648e5103223cfc015804f049e03443568df71bf601f43d387a521661b2488081d11d4207ac1c782c9075e086c3c88801055209f2190c1910cea3cfa17fc06b03fd064604480c91ca211c40c8843103fe3f6c21e8ffb0c8e43720c8c4710112035412d8f63049e0bfc7ed865103fe422c1908eb306023ffc20c8ffb0c2a3fd4225852f0a8e3f447f68ed9032220e4364916f061e3efc789834a83230324728802d011237f46fc90ab220e39cc23c832309623efc0c882f902550c8623882ff1fb60224328908b019239447fa852f07b90bfe17f83211ff514a627d91988833011483b8fbe85ff3efc04480d504b63d8c322847101923944027824f235e3c4c17c82fb1db23acc7ff82ff0c2a42d40648e510112035412d8f630c8a013c6fb8dfb08323f42238c0d500ce3b647df8f13235d0cd683e804f037a00b430b878d05d6441c238859109761e74430424f81aa02240648e5104b63d8c102824f1e7d096e0348334849f02240648e51041a096c7fd40d5819239440cf8f6301aa093c1028529008a3cfa127cfbf04ea03247288e9700963f44016807d0f4a1b240cf8f63049e463c0f68f8d061e1e5c7fd86170ff20fb41a447f99f7e09d40648e511d2e012c7e8802d00fa1e9c85980d505b60be473f4797833e3d8c0648e511d2e012c13a8fd1005a01f43d286c9049e07b41878fbf0f4e42cc06a85251e7e0d2c31282db03a1093e7df82750192394474b804b1fa200b403e87a7216603540cf8f630bd618ec7fd85251e7e074416d834b019239447e8802d04ea3a5c025807d033e3d8c31d8ffb0c661e943648089061e07a4135824e84eb03247288fd11fea11047f684311d6d09ce30c802b0c76012c3d387a521661b2444081d1113212840f682c9071e09cc13a87e90ff20902294c0d5033e3d8c0648e51040a083479f8fbf20ee3fea16ec601240103de02181de81ab3acc7fa80c91ca2059c74b82dd1ff6032472880290096067c7b1820d0a5201f43d286c9094206f431d81ed04ea03547ed80890ca23b64037852f21150356014804b00fa1e9488287a707f244ac20d84b301aa1e3407a80f901ee0c5c839851e8a5303247288089088a10f47f68fdb0ca221241ee42dd8192394474c8fdb033e3d8c1908f3f040a00a474b804b1dd601f490687a5220a1b243d3819f1ec6032472883211e7e081401481bd1d2e012c6fb8dfb0a523f6c1fc86451a0207ac06a878d01ea0b7433ac6251fa114a633a8ff48643022412dc62b2225067e0648e5104b63fec7df88251db23afc12d8ffb1f7e067c7c680c91ca2149479f820f06423f42292c04520ed0c8612d8ffb1f7e41fc0648e511d2e012c19087e50682483403e43218112096c7fd8fbf23963ffc311907f0192394474b819f1f1a012c01881d11ce60b6c84c807d03121e9c095907d09ea0baa14ac1fd205e1ca212dc0890ca60a540648e511e4a0224329825b052b01b439483291f7d096e0648e51213603247288e970096067c7c6825b1db20a54190821500fa1e9c85985251e7e0f8444090931ce5149612d80c91ca23a5c025819f1f1a085403e87a720fa3b6414a83211ffe18540448653008a076c7e882eb09ea04ac09683a5002a07f40c4904c86433ffc30a80c91ca2085416d85290f4e42cc29281d10641149606485251ca114a60648e5100fa149601583219e263cfa12dc0890ca6032412d8e50852b0a5417e8fbe852b3a5c0cf8f8d06023cfc2928295064114960648e51042a01047398fd107c2110c3f283411cf10c8609685071fe90a5604486531bfa37e400a80fd03fa1ca414a8291067a0e0c17e832087cb178c2a643e18c3200c2191c09919fd09fe41683d4833f09fc0cf42bf8d0608aa13fc0890512194c8f780890512194c0fe800903f603247288dfd1bf209fc7fd82131f7e3cfc191831d1e0109fe8898088833f02241448653033e3fec127d11323de02220cfc0890ca63a5c0648e51033e093c12dc431087a1e5c7ed424f819239440258e791ce6093c79f802b00f9093e6fe8df90086096a0cfc0890512194c6fe8df9033e3cfc0fe81fb001203bc36383c70bee1a0c0ef81e1049e44ea0cfcfbf0f4e42cc0648e510056220411680890512194c6fe8df903f60c8c18e86c7057e1a0c1f28382811303247288ffd04fe02247fd819f1ce60f842928ed90dae3e347448f630a523a5c73c87a51f7e44148c8881e8a5302247fd8ffd0dae14a47c64e89819239447fe827f009e0f840cf8e731df23a5c294cffd01123fec36a8fed0a4a14a476c4e79804e012c03e481f9dca3f6a294c19d217914961f080c91ca2067c739802704fe013403e80891ff61e9c83e819f1ce614947448fec8a4b14947fa4301808a0c0475a45258f4e41f42f280891ff63a6c1f080c91ca2067c739802709b211e48838fd087c302247fd80c907c23942258c5290a4a16120cfc0891ff60324728819f07c3110c7e842e988f2441a0cfc0891ff6067c79f8619103e3ff413f83e105d21e9c85981d105b61b5c7c690cf1f7d0f860648e51009201340258ed921aa3a5a174c81f04fe032403e8e50833f207c13f80c91ca2067c74b804b00fa067c74b8ffd0112) (q (ReplayFast.packedGroup 6 0x340a928c36b06fa09942c18571093a01642418a46a49f0de42bf886524521be2926c0e9053d2e7627d82df173920268598808a4971214523497986fa0dcc4bc9249a0da0a7a923ccd71aba49161949172a487115c8bf50d382f605e40b38cf3199e0ca40ad41b58bd206d24bdcc4f02ce314a4bcc36b06fa09944bd86d32462160c2b88c7b1a1a127c6c88485169a08441018978930b03c485c497b92b20dac1be82650b0615c401f849f0da6364463d8c41090a08d45a68209042a25e669890d31bc525661b5837d04ca26244bd836b06fa09940bd837302fa2614922895905360714011923111ed2566918817d02f225e44ac8def04e2039c651495992f205f40bc80f102f605f492081c512b2008a918d243246231da922c5830ae2127a921c231046a3422920d24104e209b469852418b0615e42b8857f191a09bc85c523d82fa05e4078498586d60df413285830ae235344c28c5a92f70dac1be82650b0615c44bd8d4d18b648f44c2c49f19de08ec4c284851a7148f662d8d4d0b0605ec2b8817d0386008c24f8d39090a24528dacd1b04da324a4c4c17b02fa48f24bdd1b506d60df4132897b02f605f44c48233046a31540e19241004548b6253922ca48341b4304860321fb0df41b990fca47f44d403e523d83be070c2fd802293130dac1be826512f646d42b88583093e41b44c4523b87560f524c2c17b02fa26144c380229317262c241847f18c5262e63584851b0126261be817b06e605f40bc829912f22564011898912ae48ec4c2495982f2262c4c38959247703646498485189948e691c8203041e307a91ccceb0412307291bd2370422082c67552379a0a080c6945233a0da0a628dac17b02fa31dc8da802303863424118836b06fa099447951b586d60df4132897b1a5a31dc0be817907fe36346d480330c8a01749198d09046218941019101236a1f7a919c5fb03bd46d6364918f03d646d4651497b82f605f40e280230bf625ec63b923303be3422919c23111ed25ee919897aa46b1b7463952338ae2160c24f8233130e1a544c9497b8bf625ec11a88f692f7077c62a497982f605f44bd8979004548c61198c54a45b41b4626522b8276065a914c2fb03b9489e0558186a43f100c1ff853aa43b18b42845219902e20ba905c75b0d021612904c58f1d3548160a781550045480e27385470a1548062008496a3fb162c89348298b5e20a487185d0a3eb11a4230864b211520a61d98828a3cf42442ea51e3883e117a8f0c0bf0325477e2bd85750a7947760cd91dba12217427e4cfc91c9610dc7ea4e2d8866110471651c58b261c143b29119207145ae19185848543165c33a916a84830e241538240853b0a841b8829c90ff162c844887e8483086c12051bf89c2208a170c701072e1a5c3af88cb119a203c3fe82e0a35f1f443b541fb8cae07ea8d5c58d106d46a62778104a1db43b4465519f877216f43b6519d8cc61d323d0c7a10e9946661c781cd05c9201e31781de84fb036413e880709753c960838f248de7165c3b144f38de613ca8cbc32900da42528c1c6f5049d442e885883aa14b0344852480584fa1f7440242e18566073411f835f05c120a62d78828a2fb086c1548240a2d71a6c2cb8764a2cb165c43f514386ae0b8a893c46d0915443e2e087788f431e8445f50ed90ce13fa874c1f122c91e4e3c98876a1cf0eb47b1c5b51ec543761d6876a9f7f16e47df50d591a23942867c3930e0a1d82860c6631f4542d62dd83b91f7d426e359876ca1330b3418348219042233a81fd03f0ec1424e2de885c903f164c3a4881f0ec141fe1e99077a04a1d8a3fcc7f9090d41ce2368486a0cb198c3a5501b85923ffe1c98e990ec13ff640b87d89ff7194c0fd4ff580d20a7a7f6c8d30ed93f6e1028f4690d31f4c4344fd1906a22fa7dfc6b10ed93e3680b87609ec71c743b54f3f84be18bc0f04f3d8732166c34487629e77139c29d4f258df60c1a789c46d09753c0608383089de301a40114eeb8d2a1d726fec71f10ba1bfc6fe4ee3876e0ee45914ed987721dac808819a9d7f19542134eb38d7a1db274dc10d03093a6683282e29d2f405c41b4e8986ee098273fc37104c139ce2c986ff0ec1394637f883a9bfb1d243cd88d89bf7219c27e4df78a06161267fc72b0ed5218609f831690bb0ecc414c71f0ed5201e403885c903f1e6c465480390aa1f3a400c65508151fe641488ce8f2f232c3cd874c8ceb233442a848a8c2b18b438786070d41140602281da896304c438b833c88e301bc21444198c4a00c2206c62b07bb00fc0ef436380ce406a1a5c64503d50c8641188630a0109d63f08030849f03f416c423780d21032117c0672411064609f8ea08193186401587a70f4a42cc364888103a212841c7821b0191035601587e107c1032631d804f09420d8c0f64089849e035406880890d5a03247288df71bf6096c7b1804f03223cfc0158275064201ac03e87a70f4a42cc364834b07ba45f473984191ff618ec30c8881094207b40e88237045e0d8e16483af04fa200c1b1441981120354190834b00d645f473982750192394412d8f63009e093c0c88f3f005601f43d3907d05fe113479d8fec87bb09d40648e510112035412d8f63009e093c0c88f3f005601f43d390b307ba39cc33a803087bb0d2c06a832100d645f21a5c2750192) (ReplayFast.packedGroup 6 0x34e421f8b9d1a8105960bd81790a5e0572023c8c91a9237e402a80251a8a316c2c181770ae2011c01f803d173a34e46778caf1a821264855848110821f9c0e8810d15cd011e4648d491bf2015416f80251a8a000c611816500fa011c69b40558c2e34e2023c7a7216641f401292311ab2451c69c8047008a32bc2948d550de20bec3894047804a05dc6778055008d451e83e8025228d48c63d3907d004a1d1c6aa87e3228f13d41758d388fc70df41b58f190d56075412f416582f605e4028804f009a34f468a8cd30a5e05941948d3685bf37e40128d451192352462d800302f2184c2fa862f0c5a34e48a382df1846011c221923109ea0bac42087ad1a6e01f4027804d0fc548c66a48c23088633bc0bb92310fca015602a81d0a4630d0485b8f351a8201f4028804d1a7a212466942df9aaa33bc69c836b0ae20de42bf803d195e144418584fb05be29d28a3ccef1aaa084c1038d37184634548c99146a32f084c69b903119dd37e66fc8b9d1a89458e0bd817d0c1a458a8a3c7471ab137e6464817d02f637e40118d49038633bc0e28d15040e23ba77fc5e707e206ca6fccd411192352462d85830ae20ffc69c8499087e12044df8df380fe118a5eac48112292c7e8ec800292b305ec0be91469193351469c8c5b00060df41b98f1f1a82440c24088c908a234f48ec86470c9a25646a88d150536323c2528277178123264648c231a723c7c6a0844118b612048818aa092b30df41b9817d02f2191c326829b01e123261b38d448fc7334c8cb8d14885b35040eec62708ae19a2018c17b02f20572001c003006234e203bc16719a500c60018c5b1a9a25641b5837d04ca160c2b8861d090a127c018823b19de35140228caf02ee15c42bf807703ba18c46aa851109f62f540868b0680ef00fc61181d900ee110c21b8d491e2a34f203bc045195e00fc61183f7004a05dc8838839085a26f45b68b0100ee0294928442d808a32bc01f8c2302f605dc0bc816719a634dc8b9815d068a15240d940318ae2160c24f800318b63534242895906d60df41328031008a34dc2168caf05f6496c5cd442d995e15c42bf8d550a22495a018c5710b06127c0018c5b1a9a121430e8959004a0dac1be826519de00c461180471a6e10b409282fd174e1f8c6aa442d890a05e458f861d02ee04ac27a840f10821f9c0e7807b040a2e8468a919719a604ec5d485471a8900c6677817715da009401e8caf021a05dc0e987e5216e490c207400392b20dac1be82650b0615c40018c77093e36340188c3d007e48c421688c91746370422c8dd49747120452348c98c3e23244bccb9d1ba923266d48dc10866129c5d1442d80060dac1be826512b236340188c3d007e48c42b88583093e31dc21681ff089e291c2408dc0885b000c6f7842d0dae377a30fd06d194510b60018959006230f401f8d091b1a31dc30f8025242610b230fc37d06e6080c1088d2d1bbe19340fe845511920a7a216c4190fca42dc6ea8f35173a3702018d06d00060dac1be826512b236340128c7700623424022861f1bbe110c10a86171946012c73c87a70f4a375483e86c9220a42ac17590d91b8213d469686d71bde10b42f186371b52106c28a854c8c6f112c0ff442d8c6e18e46fc8da90a5a112c216461f9b1a00c468489790c3e10c421b90ad1b5125e63158209239a34b230fcd8d006234243158cc50c3e1e9c83e85291be648a46b8461f82ce01f46ea8ce300a245d46d44031841e10643f283410c3e377c0188da900a210dc03e461f841e10643f28341088639e403e86d71946013c6f7923d052e34b2018c20f08321f9485b8341242639e479a8ca31dfe3702001c95906d60df41328979000600c491a857f0ae200f42858583093e187c11a8d85090a2e9c65f81772487043c5765235800600c461a517f811602c2018c36b06fa09944ac8979000600c279bc21118ff3c7c61c40318c3e160c2b8849f00622e760bb8179131500c611a8030931717940d8461f981e00fc01e92310dba31cc323861f18de11748bf461f989e3154631836b0ae20de42bf8c7f061614445ce4003800648d4001861f18ce42bc36f8c6a8c3f000c4bc89590dba31cc3238f370c3e10dc631461f804a1b74639805100fa1e9c83e90b31316315430f924a931700940228c63189e18748838529131631bc9218c7e9e6f31cc1078f3718a9492e918910118a9000e4bc836b06fa0994001924b24ba1b7492fd06d193d497636e8d89086e322a925d25d046a160c2b8849f249635f292ec5830ae219448548431093e497c836925ca4bf322c36e8d88a4bb08d49258c929b6310c422282ff1b49000e0018db0a4a710ec6c0525182121e226d8c5830ae2127411a836b06fa0994018c98b148d000e928820f0c3e00c43f2834112f22564012817d02f242bc00182751cf201440278bab992a494c68f4003800610c45d584371b0a15c42c1849f09b92eae1b5820f0c3e00c43f290b7046a00941be82651b62160c2b8849f1afa121420787e38dfe2eaa001c20f0c3e00c43f187b30c8e08d4012925d0162000c13a843122fd497601284850c3e191c4c5917f041e10c4226827500a235f292dc177021a2bb292cd12d00f9495e27d8ba6a4ab05f40bc9253852e03c2269c5e909a549464bc8647046a3cdc9284c8b890a322a928d2511e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x25a4319864d0c96192492092670ef208248538b5d16b21ac485c4969a41a011c836837d0be20dcc14f817d02f60dac687825f24ba070c001862702ee15c42bf844d03fa49044b4802303aa011428592670412013c5718b5100fa2d6c3d281150d9233247968c84a4cf31646988d1f1cea32324b4d24112d226641048d311a3e12d4646444d889a19b2932c9590cd148f614d923ca4bb009c0168c629a1f17c41be8373249217c40018d0f24ba49943138047247a3c5c9208a5b215a3adc5df52658b06420c930524fa49e0abc1548a42a4c305dc0bc81b0a4bb000c313828185021a92927ca3d056a2962894c63f225542be1078cf2a14f012c44b87f1068242bc5df807c9a1f011c2f88003181e30a4620862706fa0dcc2b8857f1a1e473460f829b04de309c9148525188a305428884fb17320acc5ad4d0f9882189c3358c1d0c6619343258c1f247230b4137805d08321b2c0f545f1800609a42f84bbf9b4210dc6c24bbd8056009c62a4715841e10622f8c0030be201dc0238c73187236240138715177a341420c86250fca0d045df82751cf2013c64f92551a512efe218843703fe36925dec62f20cd1ea63648897193d1c5633d8209041e34a46828d6d038a194c3178989249e004430845f1800601dc023837d06d608b412f862f0e2a2efc5de8c731ba2009c6c486371b4a01442f8863312b2194c0228d29198208240b3807d19be1e9401891050a2a48d22f8c6371b4a01441fb80270cf61ea46f58d0f041234a46b6825b03fa1ca44488c9f04d60c3c66f808b111a211442391770d86036c3b381330e5a17c43c64d0f8c8601440bd817900fa1e94882888d246a498466f47a98c6e369468787a9079e1dbc2f187849a1f082469488651ad91ea6028802700fa47443d4826b10160ae266bc6470d852ef6323800306d60df45de825e977f01dc001836b06fa097c61c8647177b18bc3354715886207fc38a90f918711c562188715086e43e46d24715886243e46c4407780ee1c545de843103fe2bcc221843d09a52ef603b8b23964630c421f8c289647110c2228d8095e730b421a8c288e2b01dc02387150dae310238ac04708860f9636b8d9087c30df41b9817d02f203c4853830c80ef011c92e821507c244a401380770e2a119431c805100fa1e9c3d2907d220a48d466b85150dae364430b82eb09ea0f9238ac077008e0f8466b83ff097a011c1be81770af20dcc0be817908961c5485487790cb20a6c07892410bca2eec5df8bbd16462bcc3a886b10772163c8724cd78dae3762424c04b009a32744248c8688cb1b5c6d6407787c2343c23284d324ba011c8948027000618bc10a80770c6e335c3298d1f009e41b403e8c950f4a1b2444c4cd78c2e19ec01386c719ae1e9c83e9107249711e43504cd7804e39e403e8c95009e0a5c68f40779a1e119432d8da100ee07fa269cd850c6e35f2232d25d008e0f848948027042a18e4028807d0f4a441491a851508ca05ec0bc8e551b3222340ae8cd688cb497402383e122520854013863900a201f43d29105246a14543d3907d0822196c30b82eb220e13d423c83e508ca134a894c047042a000c3448c6f18c600b49328c7b0c6e492c633863900a244a491a524b805a12f431b924b18cd343e1f084bd008e497410a80030d121b5c6878c6f18aa31ec015863718ce18e4028807d0f4a441491a8c632497014431c8c05042a05bc895807d0b661e9c836907d189a12bc1924d0f808e1b5c1b5837d04be0f8492e82150006009c93392710c72014406a807d1a1a1e9c3d2907d220a48d428a8cf50c2e0bac27a8f191caa343c3a3924aa4cf011c10a926724de340a1f0c04707c21b8463543e18b0615c41f08499000618bc29a9268a4eb09ac91e5269808e1b8436b8dc487c3011c92e821524ea49c493c83e10dae49bc3f283410dc249a46e25279808e49de3708058a4eb009c10a863900a244ac06a8059094e49ce8368c88a4e308542c185790ae215fc67b80d50dae013c0258dad1a3e096c64a5251894e4942937c21501aa1b5c027804b1bb2349c92a8c9ca4db32d4935c16502ce335a934c0271cf201f4027804d02ca334492a8c86a4cf112c516525da4ba3104932c6d7008d39d604584b51ce949760018c29186a303c023925d24c71b84618525d8cf605f40bc8637185a18e492b8c4924ba49940788c1100ae498a932d26300ba015c60f82971821498e0bd8179111a106c60c92618a2a057292ec0330c2e211483e90b3220e1f8c23c8c1d24b718bc35052578c9e48923f1c21107c101de001862f038619ec0bd857106f215fc0be807708ca008c32880450c22489428587e30df149468368c92a49708546418d1301aa1b5c027804b1c0634d492a8caaa487490c329864f1a69490e70186571a6148d6028841aa46335d49128d7a9bf305ec0bb80450251232633d913685bf17a40d8407787fe1192023c8c91a92316c0bc8d451bf2011c16f8d3d0c7201dc611803f1a7233bc21a8207173a34dc68a8d41232642ac9228d591072334c882805b0a36106a03bc213041a33bc69b8d15008a32bc0bc924500ed0b7e0238df9119235249188c2304260b7c6778045195d48c60238df91a8a23246a4803f08a633bc103909d1a290b7e1068d371a2a464403b4047919235246a282df008d451e2218d3885bf) (ReplayFast.packedGroup 6 0xdf414c810b008e31646268c55040609b45124079816a011c1be837320da0a6403c8c59189a129c898407986e60df483682990b060dac085825f016a011c2b88999093225ec03c8231174501e6675807919121914253808b04da47da4ccc43312f733d46498d1b0462129c1368b968be327ac51780ab144510ae1be83732479042e05a8077008e000c2c1837d02f60dcc2b8817d038600fc24c89590046042c8368299085617c48e892408be326544cc8481094e324a215cc59189a129c136899882170ffc6338bd51af902d68368d2318d601dc023837d02f60dac1b9817d0532326413688fd11f2008c01f825f00b208c451e4077808e0df41b9817d02f210ac2f880b51b3a25ec6e280770536348c078826f193212d452f4077808e10ac03b85f10216193458f497b8006011c03b842b0be209a4085485f8412191489540b590be497405a85f112f62c04240922d18cd2c069288d7c92f7217c2f88b0118ce10ec023842b000601dc085897b0c6618fc3218c7b244a320a4bdd12b0412083c62c8c5518be1494412897a9603011c03b842b0be2042c05a84810006011c36c82691b21217e05a8c0f090230a205ac003008e01dc21585f1021602d413486d91881133e31390f8816b17c405a843b088235f205ac0470856000c03b85f10216189c05a8c67099e08248e68c58899f014492e8c6300fa1e9c83e91070bd648b489540b5808e01dc21585f10216000c2c1837d06d615c401380b50396083c38a825f093235f48dd8f311b2102d65808047085601dc2f8810b0006160c1be836b0af215c42bf80b504be33dc2679239215e20944328ccf0a86344c28d91031751133e7988d0d220646ea05acb01008e10ac03b85f10216160c2b88499016a05f40bd81c302ee133c5a68ae712e2008c02281d5196e04345b044cf84123c7c68f40b58b0610ac2b884991602009c02380770be2042c0288cb1108a211c426907d0f62217c3d6917f016a01f410484cf094a2f4c20484f5021e37e45d24bd39b2233546494ba5937e32b412d8c84899f05f40bd81c302f2133c2c78ba51682270c2d880230ba207548ee888517a60d443e58e9a9963160c215857109322c0402380770be2042c658800299ab096c68d4cb180a2009c6588cd5239e37fc6809141229a346a6ffc4a5094e09a44c2c58306fa15e41b985710afe05f40bc829b13093356292805110821eb403e8209239e05ec0bc8cad02ce334469391e502ba34d428a8643246932c602880271bfe082468c8cb1107a1ecc8bf8c9104b61b646ba4cb182f635740bc9107081217ac27a92351bf21454658815d02ce33526ffc17d02f635740e1817700fa2d3457389710f4e008c83e804503aa1024658811516c12c0601380470856000c03b85f10216189c2c18571045a08c458087a70f4a41f488290a7093246ec36c8d91137e35d429492291bfd429e2c185790ae215fc67b8cf300a2429c4128865199e223468950a799d63c0c9394d61a0da42e2580c047085601dc2f8810b16020144027804d1a3e33644128d609603009c580807c9e3f3584412852519b2059c65b4b018566011a4dfcd0d1aea1494664410b8b0605ec0bb857102fa05e46398c391b7a3694013843b07f2014478f90a7046234140e1849908c6362458089bd137e029401180451982042c3d3807d0412059c6948b511ad9042e83e878d02161022853cc73187236f46d28f1f0876160c0bd81770ae205f48538d05038612642318b01174226fc011804503aa33040868bcaa14f3c7c028843b004e083c03e87a70f6245fc92f4f1f890236222f8c04700ee10ac78f8dbd187231cc0be817b07fe17c40e28023004a362438a8d05008a33045ad91911ad92d6e0b38cde8e2b11045ad8714a13b36142208db89e3f17c432c8b1e95c7097c35345f195c617c40018f158c4e3c5461a4ae3800617c4313804715c6082478a8d2695c7011c2f8800315c631640278f1f24ba01f43d286c90f5609a463d4f2d80fa44d43d54f1f95c610ac635844118c52b8e2f8921315c5343e36c8d8095c7011c21585f1000609a40138ae3009e01f43d286c90f56471c6ec4ae395c605f40bd83ff0386008c0228b5d995a059c66891751a4d2b8e0138ae31a46346c675841916b741c479a4ae3804e013c03e87a70f4a42cc36487ab1a1a10646c8466d9a46346c675848104622e822f8c42b00ee011c6398c391b7a34a46c4804f0412009c240844100fa1e9c3d2907d0d92441c2f5889703d649d464f442b80ee011c2f8866d18e6378c61c802715c62d6c5ae8d290412013c3d587eb0fe242cc1a0807d08620f8464f842b12b201146c487151a092d761ff817b02fa071432c8023008a3624682820f08321f941a0925f085710ac73c4b5b808e01dc3368c3915c60df42f8837316b60f8414f8b5d18e6327c6f18cc11b12343c84e8d289a1f0fdc045804b004e06f43d587eb1ba21e3486580f519bd2d761048f0f1a512d6e2258dd095c701dc33685f106fa0dcc6d2924915c52d469228cde95c701dc3368c390be2378c639804702fa05e46c484371cea03c464f4969886e3622336c66d1e3e30d2336c36b06fa343c12f80030c4e17c4023837320da0a7c906896908ae20fc33692410c962d54104926692d34834023906d06fa17c41b9829f24ba160c2bc85710afe)) (q (ReplayFast.packedGroup 6 0x115401984811bbe42ac41e87b3016208b40cf89110045067e0bb803f1b9217c20c0c4bd0b0615c4051849d1b1a04ce2408aae81bf037461e84bd0b0615c4051849d00c6000c6c69133090237bc2558aae81bb12f42c18571014612741be836b02ee060406e804704ca01c46fc8da881bb35c4045818101be41f401385790afe265c0f48def01ba464403886591b1a2194854908b215614f42288dde81bb12ac02580d11b5210ec2938ee504d6211c8b39177033e03740998ce300da0ca40fc41338af215fc098851b0266150c4eb878c83d3012c06885790afe05e42f68653051222445ea916719c6150c6d4819f094e223428d884d168e275c099879481bf012c068884501be37bc2f68653051222445ea916719c636a4446819e81bf21143dc804b0956037c1358bd51b5210ec7724181804e012c0458d2d037a060467184a31a2608146b88d090a4a18ac66281e901ea265c3c687b92226037c2558dee932f0fdc6c644a38bda39e489a84a28bdb11046c644a38116012c69685ed1bde060467180271cf21e9c3d2907d220a05047818da9132e45bc2518dde932f09ac1878313232a0222251c6510cd6363430984a2830334b4013804b03022bd473c87a70f4a41f46ea86c903da0c3c4cb4dd58bd6128c6c64af5887611146d48ddf22ea37524cbc7a5220a05ec0bc8f031b5201bc0ad45ed84ee19042559000830334b40de80270096022c068837d02ee0dcc68982051ae23424292862b198a17b40f480df0f72444c1518af5132e06020f4c27703d117b625581e9a22637ba0a0c1bd0f6e1b240f581e901b617b40a087889bf3129c5d44dc9840e34226d8c5bd0335344e696820d1bbd343e21d8db081e305f40bc806901e1335602f906c996f35046e287ab1a4532c62cd83990ec532b66a084a51a79322e80a83d4990b352421e8d3c98ff110c6c24c49993e10e464a4c19974a303e25584a71b592f560388f0e97a7166c3b14ba993f629240558aae974b160c2bc85710afe326485c84a519292e8e09d8cdc963f05dc0bc81ae9017202c68a82151a51202e104820d1a911fb60bc8a070b060df42bc83730ae215fc14f8a31144a03646478c99217249042528071192910762de9093202243ba0e7c43b1e6106d60238009184610746088069036a0dac1be87ed04ca202c61e8c0f046a01ac6168c1f00ce30640bc8b131d3a30740e787df0d9204e4750480b9d3a48e23f6c1b5008e1074608806b00d2019c3138c1f18460df41b9826918820a6c13791b30fd906d6023841d1822303c0da826b0e5906d66088c23036a30e23f6cc19183e30b42bc837306f215fc62483430a86146c1898bb2836b01a460f820b009201ac616864503d61fb440586dd187a00240bb8179163e0ae437083cf036a30c2396c17901d91076611804706fa0dcc068841d185a01c414c8ba318721b743968c3c974710746168f151846011c20e8c2d00e2307c136837301a20df414c8c0f00120dac1328c3d1d3a08d491c8b488e5b1b5c62086ed8ca2474220ecc23083a30d4607837d06d605e4376825f183a08c43968f3715e72c4c06c8b4e8e5b303c6118c1d04620dac1be825f1862129c52446ed974a308c20e8271188209ac7fd8ba318720c3c329804700da30642088c0f003230a45798c8b187a19ec31786c5226e1d9c37687310e5a31225d1c04700120df41b58e9d04d2099220ecc35173a107258fc22d163d10760238ba5083a07c40368c1902f230c42538b979dc2285a20ecba3008e2e940368c19181e022c02481791752037c8bb8847172e310431f841d16492e5e5d2865323a2308c607837d06d6099461e8235172d2ea661a8ba5096a31043298c2323a230f436e8c7e974b30d40688c2306fa0dcc60f829904da05dc0bc81b10bca2e8e6188b4d894e297a58fc231100e30724c5c17702f2262c63744ad82f605dc0148bbd095a313a4bdc26b01d901de0bb817900ed1f8e8118a5a808f011c0bb817905bd01e66c28dd1086a368203bc3f1035d011e00187e312f6011c1348dbc808f01dc03c897b008e359443280871b9a1d1c6e4404792f631ac02385830ae212641be836b02ee097c02c82110be1262621c843f1af925ee02386e1000601e42c1857100ee071424c87e304d2096c023897b06fa05ec1b5817d1b1212044c483ff004600fc12f8d050462291a4c4cc9f1b4a129c557497b8fc6000c4bd826918e525ee37080468fc72c7c02387e31b8a1b5c6de47e380ee01e41be837302fa05e43f1803f12b225ea3f1c04700ee2c7c3f185830ae212641be836b04be2e945d18d0f1b211f8e1168989169a1f8a4c4c03f13112e963708c72969b2d3463986d518f52d3611886d91a192c7e03c837d06e605f40bc864d12f749340fe47e398d608c402c410b8222471203cd06d00f102d62c185790ae215fc633823119ed01e61be810b016a011c0018373053225ec03c92410cda266458087e30fca42dc85591b49603327c1368d28933333ac1368c888cdb19ec8d84079816a011c4bd837306fa0a6403c836b0216097c3368431133228f41188cf5087e34124ccc5830af215c42bf8a25215a2662336c04712f60df403c836b0216097c03b858302ee15e42b8857f093217c491b866d08aa26664cc8d1e8cdb48dc2c185790ae215fc856866d1333080c67b497b86e6) (q (ReplayFast.packedGroup 6 0x34a401386451d8107a6023804903d20c9425086e11a290c9602380490fe20d0403e80270dc2316a0f4cc6b1a46009c91f84a081ab343c6de843d1b3902d66398c5318b2320c21e889480e717b405a80731b4a325469e807718ce000c5a38e790f4e1ec4013808b0c5e011c00484ad08c901ce00180b50c5e17b40238049001201dc06a843d0c7201cc0f4802700fa44ac3d387a50f6244142598c8f064a1b5c653432580da321c35683248967011c03680030c5e002404584b5064a3394256c67b03be08b492580b0864b18e4024841b0a2a22340f19243000618bc004801906f215fc91881e105f60c9437c88c91c050c9672a861e83d318e421e807702de301462681e90f4e1e9483e91052282106c25784b3094e49741928c6283d312b462f4073a4ba01d402380730c7210f4024807702f201f43d286c9220a106c28a81e90c32323244bd21b195507a621e8639008e012403b807d0f4a441420d85150d921e9c83e807500e605e40f48d150c333c9c75041e980ee10f400190d924ce19ec3508d1b08f2050e30b910681ab011c02480771a9231cc64f802712d201f43d286c901aa337c0368d290c8a225a06acd49193e31cc02385ed00ea04c403989691cea378c32980490006009c03b807d0f4a441444692251bd502d62f68047009201dc1be837302f244e45de8b4900fa1e9c3d290b3220a02d41fc8af304d60a640f8806d01aa35246828c73193e337c0dd82750462022c3c685eb1626050c20d40d587f2011c0248077177a01f43d287b7220a18e420d80d519123154667808b01b6050c0a4896b0f110356023804900ee01f43d291050c72106c1fc87b70f4e06ec06a8c8f18b6334c045878d0286036a06ac61900ee18e40b780d50dc2301462681e918c502d66d28d3d016a220467c4b4992d236945a3c4431af92bce5de91390bda01dc0bc8b4717522d3c4b480b5192a2bcc5a44969887a25a25a7c0770bda2ef45a38ba90b0615e489c8047009215c42bf807d0f4a44145a78a25178a2d6467b4bc5808e01245de807d0f4e42cc5d486b5055222046f14b5999123b946864b4f969e0aa45ac4ba9990a34f46478d491aa218d45adc4b522552d1e2f68bbd2272011c0248077000619ec5a38c851a9234e403e86170f4e41f488386c708f217d48eb4b4780ee289489c8af58552288a4ebc6410f5607ac4cbc277191d25e669488478dae34c20a0cc9919b631ac69184ad004e022c1368140895b01f473c84ac8bdb211c6a48c5b008e01ac64780711a2a012403b91471df217b46a84847808e0dcc035837d00e20a6403b85ed101749045124807a1121d8a2f6c373008e01ac1be807105321bb400140f19a4609b464c4077800603c42f68077108e18bc099804700121f840f082f9101601b4403821516b63302403c5ed00ee202c4238133008e01b44034847908e35241098cee908f08541078d0480ef17b403b81b5184630e409982111839201e2f68cd31a92084c677862f0266011c004919702ce32ba3f0cd6d042a34da2f6c12f0bd91b2e9338d148bdb17b40998077036a476432686cb01ce47641b9864d0af2191c3bc85ed026601dc0da86cb0c9619c41f887850f5b17a423046cb9a32082469b4133808604ca2f6c077239e17b230fc37d06e6459c7fa88648bdb48e468a8cef040a308a140c3ef0efd07e6037853881e3000c2f68d6900ee160c2b88b9d0bda1b2c31781f904a6010c24c82810c3e03c43d6461f8c3e309a3d6cb9d0d9607e4021800904a617b47978d751aca324425585830ae212640bb8ba918bd1b2e2f68077184e01dc2f687ad239e1b2a3d6c7ad184d1ee639b83428f5b34641028cf28d9735b41098cf28c3f35b41068d18826718bc12e81de80ef04cc1b380771ad104ce03b861f007e04cc6b68cf3040e3462099c0090076011c2c185712266357462f8d751ad22e7466a84991aca324425581328c3f01dc6b680770c3e1b2c69b820b1a311b2e03186ca8c3f01dc30f8cf3040e475468c4795892a453a38ac4fb17891b2e8f580468c3f00fc0fc45f182f605f4304860b004517b60bb81792309149e2bc81310afe150c1b9837d053235046478d3d1a2a35446ac8c0f04ee146c5e344f98c9e1b1a251c5830ae21264023805f00ca35046478c5b1a7234f4253813283f3094c403419f84d6067a0f4c051005a01f489587a70f4a12cc257907d220a42fc91a419f8d9207aa0a0c1410f49060636591008007000c4bc8dc081bb0df41b5817702fa031c065804304c103260bd817d038a01c401140038192000c63b84bd06fa0dac06e817702f246146b840e782ee05e477f40df8c4a00e43f0910081bb09842c181770ae2125c06540c9800631dc02184bd0ae2160c24b914e8007028c06e8ca30192000c69640c981be30f40f180c901ba328c0738d131ae21494662818100ce059c671418181ba187a073c4bd0b0615c4051849d1cb23632064c0df187a009c06e8c0902de34240c08ddf088a084c0738d2d009e1b5403e80d50191039e06e8ca30146000e0be817900d2000c14380e681e30a1c07841819a12363406f8c3d004e037465184410e2a3cd46a6884109f21eb4696804f040a01f206fc0dd19aa328a06ec4bd0b0615c4051849d02f605f404580dd187a037c69681810956129c6f78da907fe194403290a91b1a) (ReplayFast.packedGroup 6 0x32643df8ca6866b013c0f1807d0f4a1b2488287ab196e3c0c6d640738012011c22b8072816b0024023843100e602d421b84411b3902d69298d7c80e7125426b40558012011c0268003016a01cc8e380410012015484e804f0086009403b800300fa1e9c3d2907d0d921eac19a91071a06376423c80df045a46ea19ac0430006189468682e98c4e05be33d80e78d420304351405580aa32d205ac04d016a039c0b78d6884e7044408789f082df15fc00480030af22094134861f0a7a421a0b2c0092159039e00491c6816b0134004804700822d72039c64b0c4e113202ad26b1b09013603a8073009a015421e8443164631fc6be85ed001201049364055809a01cc0018d89088236f43ca8dd1086e369400480411982059c0b28cde809b01dc02a8d491b1200b40268d2902de369405a8645009e01f407387a90f4902d602a804d1a52013c0398003016a04cc682416f80aa0134694804f00e635246c4802d00ee000c0bb817d02de002403580b5193e01f468287a70f4a097483e86c9019a463c0f4c479229905be1ff805500e605ec0be816f1a0a07460e18043004505be039804d00aa34a403b804f1b1200b403e87a7216641f431280b505d6074402081111981013602a807302f205bc1ff80c903d235b40268b5083d301540398d8902de0ffc06480431a0a18940208cc100e200b403b807d0f4e41f4859833505d505be001817702fa36940b78d0504ba010c062416f80a2362405a804119821894028802d00ee000c0bc807d0f4e1e946b6907d21664414175852903a213d46f382db0c5a1c4c3788deb111a2d4205acd890c4a00b403b817702fa01f406f87a7045a41f417480cc80ab01cc001816f00aa02d4039834103d209cc20884d31b0107a603980b506820ffc1f080c9008207a21f0c07300aa0d0413980771a3641b4027807d1a72490428c4273800609cc004914e8683015405a807300ee000c25683410012012403587951a8218646914341895a02d41f083408c33326491f889887c3000c1be837324661bb21a0c4ad00aa02d403b837d06e60a6c1a08d151a8235446a2844b07c2265c5aa45ed8f2a000a1a0d06d24820d04025807d0a331e9436484a112f10d0636b8340895b01cc05a83ff019201040388055095a32bc65d86d7199218dc65f44ad80ee02d4039861700aa12b43d3907d21660bac03883ff0192010c30b8334895b1964038817d00fa059c02584ad24aa0d0436b919b19a512b6025884919310d062c185790ae215fc6b040558dc2015219ac34121a507a60bc8cb502ce491a02ac07303d20cd40048043008201dc6778d3900aa32bc2328c8f009601f43d3907d21660d04175446582f2452a19ac07303d20cd405a83ff00ee12b4232807c895b000c3d3907d0dc212b2232c17b02fa01244778022866b453c03941e980e6000c0b7c02d005604cc67a40b580e602d4232816f004a00b43708335000505be03a8077000605dc0be816f0dc2031c3ca80c50a3208b412e884103d2091228cc479028609ca259c25d018905be0018077001205bc25984790a3241f40a186e104e505be0218009014601dc2c185790ae215fc116851920fa42cc4408cf702de33d228cc5190f4e01f228cc17d02f20144027804b175512ce0bb80ca868304440e8416f8c2e0fdc03b816f00a218e403e912b0f4a441420d83410ea61d5460381bb0f15119603b800302ee05f469e8051033e01f43d3907d2166119425680cd0082015469c8caf05d614a427a8f191aa912b623c84951a8243dc69c446580ee000c116825d110233ba0f4c7e7110102d603980b503d21194051807702de014431c912b00fa1e9c3d2907d220a106c36b8c0b068236421f2c22d01990d062d986170dc2441c23690be866b453c139c4951b0107a601683e4816b02d403b80d5033e2ea206ac06920d902d603b837d06e60a6c05a804f01aa34f46a888b90e5a323a0cfc02d1a71051612e80cc81cf002483640d5816a013c1be8373053601cc051807702de1b5c60580d500120094021807d1a1a09cc4c240d580061e5436b8dad00ee160c2bc85710afe05e46e28efd01da42e205ac8471a2901ce023807300d202d406a89791a29035603b804700e601a405a85ed1692035492e863b008e012403b807d0f4a1b2425080e704de34f435a912a81cf37640738d7481ab011c0248d4918e634a46f180271e5902d62f68b4900e6000c33d804700ce01a42f6804900ee035405a8c671a3e3364013807d0f4a1b24250918704d613e46da40b580ee011c02485ed00e601a403380030cf602d406a898b0c72034403b8179004e01f489587a70f4a1b24882814519a225ec25041458c72106c2d983f9097a000c33d86ad00ee05bc4468519033e1284750826b028a13e460683351b31067e35680032486489469a40d59b4a31cc6948cdf004e191444a807d1bd61e940cf84f8816b000c33d804700e6019c03485ed00ee03540f480b51b4a34a466f889509f237aa05ac5ed00e60354023804900ee02d43f8834124ba01f205ac0770bda01cc06a81e9000619ec023806700d213e405a8d1f19b2461c6da40b5808e01cc0338069009201dc05a802700fa1e9488283250dc2348c66d88951b990c96669888d1ab107a60238069009209ac0f48da51a3e367419284a083d3011c02481e918e6)))) (q (q (ReplayFast.packedGroup 6 0xc2066d1cf000501ce01c86251e3a0bac23c84f50a81015600186271e2e000c26780030c4e009c03b837d06e60a6c02a807300120124066805f1015037e03b80df0b0615e42b8857f1a6236446e28dad1d7642e206fd24106fa0dcc14d8140819b009c03b800302ee05f40da8c41183e1eac61480310fd6125485980cd045a097460e80b580721894880407380ee009c001862700aa011c05a803b00e600c205ac0030c4e499202ac37d06e60a6c6118d3d1a2a0c94026804700764992026cd3d00ba35440bc805f00c2323c4eb8cd3096a09dc3f8884b164900c66168c31188230a460f84330f7d009e0018027009a00c432680b48063000c02680270862133c0138055177e064401880df04de05120c8cd1f086e346a0a2c02700aa037c1be837305362e740a0c17901da297c60c8ba5096a367206fcdad086e364202ac04d004e000c313864b241d012e0358464804f000c0268627004e012c325844c8097000c0268055004e05140c880310c4e01dc6be85ed008e012403e87a70f4a41f4364804b00d2347c3d58dad0cf6191c363826b0d4207a40f5404b8322000c0268055004e35f42f68c670062051403b8047009201f43d387a50f6e1b241fb837d06e63254134808b1b5a0a7c4eb82711a3e036c03689671ca63362013c19100aa01dc0018179004e05040998cf91afa037c024804b2296325206fc02b00fa1e9c83e817702fa037c12b8f1c8283009c122846507fe01540648141009e012c646414186e60ffc02a80c906fa0a64018817d02f6091401181c30be2009c026864b00ee1b1c0a04245804e013400183ff00aa0324018807706fa0dcc024806b053209140998140848b192c8e8414182821b646c08cb7005a48fa0a0c17702fa34346c8802b01be01f411687a7019a41f47904027848a01dc02a80310322011c0a091030092000c026862718ce009c03e87a50d920ba40348d1f0f5614d46d642e986fa0dcc64a82691b5a306414f8406848b011c026806b008e01dc00182690fd9050602480191b3a0324037806b028235920c8c04d0322009c0148245177a313c2928c5e848b0644015802d19ea000c02a81dd82ee05f42594145805600b40bb817d24ba33d424a81448323015400181910f2a07740c88051082200c402a80770006091409982e900fa1e948828b59066a2e9460c8ee51b890cd6028807700fa1e9c83e817702fa44ac1f0863f045a033423c8f1d1b210ba60bc827580d2452a122c37d06e605e414d80ed064a10448958ba518320cd469141dd8322000c026862700ee19ec32386a10d4611e424a822d04ba077400184950c8e19ec02880770d8e09ac122829701be360464984a71461091603b805100fa037c3d28d1b0d920d2a0eec05100ea091467a807d0f4e1e9483e86c9220e17ac89584a70d8e32241358297069633aa0cfc01922890646001804d04d20ba4028807700fa1e9436487a7008e0fe4018804d0b0615e42b8857f03220774036819f0bd617bc31f8c7b2172339413a808b0f1a03d44df419f8b0615e42b8857f2256067c85c84a71b8a115c6ec419f894a12d464c845719390646028807d0f4a1b240238069033e064425287ab1a46115c693419180a201f43d29105008e01a4192841b00ce1b24698819119c90c9631f86451a610ba603b8a2c83bb104436592410695067e42f912b0c7e34c206ac077000605dc0be80c7018a11e4116825d19de1894215403185d2350402a819f1a7a077402680771a7200b40188649064a2562018cd3906fa0dcc0bc803101aa0f94647806906824894001442ba20e41c488043e5805a0ba46a08003033e34f40ee8077094e44ac31f92251aa103560188d39005a0ba46a08055033e34f40ee805100ee05ec0be916300fa1e94364910511aa34540e2802301aa323c2538972806334e401682e9033e34f40ee80771ab2190c0188d51195a44aa018c077033e34f4028800303ba0ba46a08d39005a0c940188d590c8619ec89584a70d8e0a5c64740319ab2190c0bd81791a2a225466980310a2a106c0ad884d061e1fcc75043259ab2190c028807d22561e942539105191e019c19242e9809a0ba422b8d4485d3000c0268d39005a067c69e81dd00a201dc1be837302f20ba423c807d0f4e1e9483e9105099e3c746a88cef1dca20fc6478341853603b2174c4dd1a89077621b8d38833f35140cf804d0006192c69c84410859067e0ee806b191e0ffc02a80c91a2a013403b80031a8a11442678d51033e3ca20eec3ff00aa0324026864b000605ec0be8023016a07746a2425788f20f920eecd1506e60de412b917508a235641a18cd3062626aa05ac627241d0156026800300aa34e405a8437088234f46a08d450c96077205ac04d0006473c02a8009008e00940268077000634541a08d511e5211946474055801201341be837300aa193405a82e9053e07f21f0c7a70f4a42cc88291410bd618fc8808d0c85d30024232804682df129489440b5809a002402382e90005015605a80550012011c001804d0c4e01dc0b780091a36347c21b80251a6210ac31f8b5b191902d602a8009009a01dc00181e3009e02d45df8341085649041f087a50d921eac0f586451b590f86012807c868300241748046816b01540048047000601343138077016a01cc0b781e3004a00242158335192a) (ReplayFast.packedGroup 6 0x467c8528db096a312147c94b4f81462d363b1905d01692d263ad8225070521ee061887a968f20b41eb49898b6e2622592c0a3218d2c8e0bd82cf20592bce2cd839915e6061245cc0e51171207e37f881e9603047c8f04af59d7a0692579d05d10751f3e3fe87ce831f063c061916a93af01b40fe49bf8e1a0c1a4d5c119023e008a4ccc5bb21dd265e2d1849693170eac645814a93130f5c4c2d015033525ee344875e92f319ec130497387420ddc176825e92d7048c0dc48a78402229c034807892d317d48f74237846e229c03681a492cf04fc0b4495983ca3d0246ac37706d20df442348c786ee0da418248b981c6008a44cc2cf0045225e1d0902d209e0b4430848958b4615042844805913e0ed4402488d8dfe1d2243dc5a7032521e61c1884b0b09217e37d830a8ddb1cd4376484d85361fc414f484b88e611d41154849844e0a8a423d04f1cb60e0a420c0431d3920fe41690170191202e1d3904301911fc603487288fdb41041ec47e785a20e0a3f2c5f90bea1d023aac3a10ea91f8e03688a68f6f322c87747a9892a13623cac05f00f11e3e234845f00ca422a3c6c2210742009481a825e8eab09843a9c2e707051cb62e483cd0ef11c4e09181928de71b0430846ed8e621842343c2250d0d1b2e41a83d48cf320ec08386fb0a1d18de1d5819a8c3f0e9406182648c331afc34345f1878a0e0a2f7c0431d0117b60a485eb8b6e06622dac8d1106a0f622a0c57b092d14d61d081230186064a294c6950de5149e0c4849a84f71ab413d451984c6099c11082c289cb1d4487244dd876e426a269c5ab206d042e1c9810a899f12fc8fe44b38b6e48aa256c5bd1db1128e1c88e9a89431d5433c446587fa1392226c75510f5112e3aa8878843f06fc10f442d872a0c6a174c5bd05d109161d98244816b0e6405a442b80723c721a5c05d0695101e2c990ce87cb00dc29443e18c56078202dc05b11190dce1c6902686833ec43a38fae864b0ee480988d306490cd685a90e307b50c962de82e903321c5c098853c8637166491343198b1e0e442e8885b24110bae090819285d30ee43b542718732166c3e59017030a3c9441d426d8262436a12bc593021e0e640c242458b6a33fa0f4c5b5075a1c748d783d883bb16bc2e841d18b56163c2e841b5898e17520c8cc7118de16120b2c78f0331052e2db813b0331051615788c6828316c43a885d321ca220c3569013091a03440cd40f18766415a06fc5d121c61daa06ac29b053e025477840cd87423a2418240c9871a39ca05ac59b030d01e61e68cfa80ef0c6c1ab831880e7013c250404d82f605f40e840318ca21b0a013c5e30ef900960138025006230d2025cda11b0a10cc6dc403181aa01dc0bd817d009a00c40e288f1004500c6026804702f2452c026804701aa000c0ee8031086201cc0be837d02f60dcc14c804b133223e447e8022809701dc01884310006035402680470f2a07748a7847902fa05dc062822d00e6012c02a8455019a3622026c02500ee15e42bf806500c6017c030853b06e60df414c8179144a281c51a813b0192334a018c0251a8a0094018804706e6018c1be805f053202d402680650af215fc030853b02f201e40a580c999a209b464340b580ca15e42bf80610a7605e45318ba314150136018804700ee000c26780b506e6018c1be805f0532019469e8d15064a013205ac04700be0dcc031837d0532202a018c0d5004a000c2bc857f0f2a0774018895900ca018c02f80610a76000402580790c8e192406f852719b9012e0be8177018a08b48a784790006077403b807300aa03c2018c0d50062012c04040558c4a02d2025c0d5229e000c0be8177018a1a740ee8795004a0194031805f00f243f406f8072806303548a7800302fa05dc062869f0cd10096018802500ca114c02a4031804a009c61180310896114461886e1187100c60188027000600940258c39173a2c8a025c6270c9619a2018c027036a009400180311872012c0b28c11173a30c461183ff06fa0dcc0648c1f053209b42678c4109562eea018c027173a0502012cb9d004a009c0188141a4c6308a012c02500aa2e74018802506fa0dcc0bc806300be0a640a08d9d192a26243f1414180ee00940188b9d02820dcc031837d00be0a642bc858300c2000c2b8857f028a32646468c8708721efc44a8897217105160128031173a0dcc031837d00be0a640bc87e3086a10e46c0414180be34f46a08c8f08724482018cb9d006236940138c391a92009403b837d06e636f402a806300be0504624829916022d3202ad1e9008d0096018807702f605f4218802508b2035402a8d491b4a36f40a081451a520714011906d193e129c48c414582823bf492f414180c6017c6948efd193d0356004803b008d0156001837d06e603540ee804700c6017c14c8077000605dc0be84b3008e128c02f8a250dc2015206ac07706fa0dcc06a8047094644e4031805f15ea0a6451240d5886201dc06a807281e335f46c08d1b1dfa324a06ac17702fa031c23c80c5045a033430b80b524ed03363708d80816b00e4215407399de34e401c80d4804b00c42318027036a10c46148003092a01dc0bb8795019600940208043045a305460e80b51d161f9427d90b7188a18b4039405581e23502018c02700aa117461184570006189c03b80cd2226)) (q (ReplayFast.packedGroup 6 0x42440cd4f1da2ca287a78bc58d0b1616245fe4f158326008c2b581049e1f0c1c37889bf994626fa754cec71c4a059c7544f0190ae175277fc389071a2942150c39705413bf61d690091ec50c6e055869906352f4e1da814a84c70e643e59017016a2f4c05182629df304ec65a814a9def1f7460544dd89ba41542944ef18b32128a770c4e706493b7682a87629db3189c8334ecb8c621c3a199c3331d950f461d383d08f77017c3dd4c8d80163232765c0ff1d831bd416c431787620c5a43dc3a510f53aee639807e85d716941d280bd05d53ace03690969c97081c7254eab8b8e462a6ccc3c31b313a6e809814a9d1747e401e80150259389e34b8e2685c70e1c1714e818d2e0dca73cc3cf036d39d6022825e9cb7067429e4e59871a1d8a729c655222d389e380875e993b0ee464e8f629c2f02f40c94e0ba0ce19ec3624e03980e486403b4dff813a37e62d1849e9bdf027423b4deb803600540754de78bee1c3a6f1c5a30a21098e34482629bbf1bdc27782d89b230aec1de839d1b21346e1dc8d1a9bb30b5419d4dd58786418a278c4f10df13746302860b0d852d5680988d316a93736382859302223ffa6e4c3871b7137161c98528822b045482e840697470e645d14dc1990a128a6dec3f11edd1b162fa86c49b4b04fc6d24db9875a0f526dac723203d36c609d81689b5b1bc439e4bbf878e2efa6d4c64b0c21323600480ea8f9f0f14646431ba2fa1f3c18d429186ee0a42657ccaf0f990afe27584e905b10a4e14982be9afb35f46b84da587661cac8aa82449b4307c414c4d9d84424134130804307c1366680988d309620ddc5aa4d918442357446b87d716a91f1e3e388bf0e953636314866b0c021c3a6c4c62b04c535f63e988d1208935d63da821e87a30f4480f4d718b36128a6b6c64d0fe10f4690c83d0822b0e442ca8115030935a62738d689abb0e642cd87cb202e35725aac3b916a935a638b853c9acb00f409345ed876217b26b0c5f50e1d357605a905b0ec535661d98fbe9aab1f2c0c24317829216dc18b8ffd03313546006801500fd1d962cd83990eca02d26a6c0431d693526108820f1c653516021804106051bce1d68fbe8d7f1afc3794d418ca61b0a45bc3d90e2e22dc4174d3d801204a2067c0cf19dd34e61838045060934de0c48caa9a6b007c00880c49a6316f41dc81989a5b0ee46d84d29824a4232693c5a3093e15ec2884d2399de00fc1814d158cc634547394d1f8c0219aa68dc3d5202a302a68cc72d065a01e2424c6030c9e21240114d158dfe1e5a689c41f08cd343e11380b9014134160518d049a1b1bec7804d098c5618a4184485d875a16e41ea87d110b9341608381929a07151c273908c82a7054c8744cff8c5a1a8a0ecc1d906110a463b7829099f7071c0e2829a99f307c48748067053933de2e2877899eb0e8c3898123195509d614f8275053533ce1098e2299df0c0c65181de99d7017c8a54c15982a302a672c62f0d45338e3ad91c885230a4419d4cdf89ce151c66ec5a30a11336e313866b19b317fc3514cd582a605340114cd386823eda3f3c7590fcd334614f8299199f194c3944cc98b4642ea15fc09b057d331637e878a99831e540404b018b4e0e8c5804cbfa3f247ac0c948618e46218265dc4ef0b0932de1c483d6996b1f64657d0e102d132b60d387869957328c07b8302994f23143b144b18b7a0ee480988d30961328e1818631060d17c616685f0900b086c40244fd872e39ca243c4fd0ac2121a64fc84b0705327646d87dd029532661d683d6992b171c0d24c938976158428f4c91a04a20ea647c10f188132362e381570349201635a88048ecb1f4c3b24c898afa15bc2854c878b9240ea622c6471889321682083d499071c8c27081658b6e059263bc59518ed31be6378ef71fb6389a637cc6f041a084c76e4c7fa1c205b263dc595071631de087818498e7017c031829885df0ddc177826098e308347b64c6f9c16081c70b4c6b821e40e2606c3a103aa3032633c6030c121b0a631d1f9007a00540944c5f8ca61b1261ac649186a1cf262dc21504123d42613c39920552d761dc85bd16ba467a3f0c7e1184d31667658e2f02ce3aaa62ac4351c8530761dc8c1c98a70b3419c479580c21e52602c399180930a60518c28969b0e642cd8b4c8ecb23443b24b4f8b360e641bb8261169e097a627c70d06092d3e3448b4e989b01840ad4c49a22619ac622c6490ef112b638f84ac8a6b169429a48698b36095c087886898830e6481587d321a930f622d867097571ab45d5486990d240e261cc3b71ec530d62fc866a98630bb41c1448b88d6122a616c8cf0f3e095a614c79f0169047e1d081d5023e0c0a58bc05f162d308e0308160983f205c03b4c1d84420a6483180d10d5a30546d840cd83ae033227bc06109ed30660318728982b40448cf4b4787962d1a608d1732349303e1e4902c981b02f412f47138b4a1c4a605c5bd21dd30262cb84830ec5301e1d383d4980b40ac41d8bc7820e217a11bc5c9079a08da5e2c38d0ec12efe39b8778977b20ac1ec4bbb8d82437a5a3c6c10d7e225a120c24107121fec5a34bab8e2e1de25d4c3cb0d820a6c453c6570e5908de45382370e592e962dc8eb297471b2c46e4b9d884214fa5aed011033112c617484b103312d6e2b5857b093d2d660e4889896ab) (q (ReplayFast.packedGroup 6 0x2d8460b870516fa2e0c8e8911c982f15bc2be851123a232ca5b0c47f0902331c0998c508e0b2ecc3928cbd0e0a1d643868bb3197a1044024875b0eb20db41bd81c3199a0c1c5af81e1002200fc0218611182e118c62881cf0c8e332a382c36d0ade0dec2be862f0c62328c6638ccd0a2211fc5be8b830e0a2d82746c7570ef92ec63188bb08e7b1d643ab865706561cf25afcb7716e21c145af4e7b807e0be46a8812c9c031d5c1f885e90f05304e3a380271825317e3ad875705130a2462f4c1b808a40c2609d1d11bb52ede662883897671d5c8ca4bb18eb20c04644870c96a71d6c35047258b0215bc24c8133092d009e3ab8026809348343928e7b0092463a392c0491cf646b4617843518551ade6c38da3086636ea212c37f06da076c0f0862f04c901260248da91b1601243ac87571b0e0c4c8ed8d9a86271d1c6af91d11b2d07be3a38e0080930ffc3ad837f0b021d641c0857706ea15bc3ab837b03860fdc75b861708863a948698e530c2218cc3288b53009201bc0358065084a306c1a182a3182630846258c43062609dc0de8bb317622edc0f786b70e4a48525a9ceb70886070c75290d3086210fc7468c210eb21d6c1ff86110ca2310c2bb856f0b020e047298c4b186630dc1ba837b2196306c1a18313235e310c610837f06ea0a6c612820b16a53a9675b8443086218c431785f50c2e0fdc1868ea5009201bc03880651836308461b8c3f188e304c31d91b1188619dc13b91e523c2312a8f2c1bd0dde0c4c2f987f303dd3ade6d48eb7187610c47ff4da9838618ac6d44eb7888210c46df8eb71ba52d4e1378b528e8b1d643ab86550e893c8e0168f22a1a71d6c3ac83ff21a547863ac875723b5477621a83e4a3b71954296873aa3af185c22191d2a3a31d6417d8ecaa3930fc43a151c78eae22b43be85e91b7536a63ad875907fe36a28abc04304a2455a8e2c5e70e8547064568d6aa3771d5c0138d6aa36b12148834ce58eb633928d8c75b0eae00c28d7c75b0d9e30fc672c25319c91d162968744a35b10f42218d7e915b1d5c2f3877c8fdf22b43f746cd8eb61d5c32886cca3371d6c3ab86d7006235da8cbc6d71be146562f4877ca31f369c6c584371875461e2658695100d45f634c8697156d093e176824e995f043c6578c7683bb0eb42c681dca2ef1acc272480581b220128bac3970d2e201a5a3c757168d45be2d8858d1e3d45ae1ce8d5ca2cf043c613862390b60742207c139196a43ba0e9c625081d00d601a862303a5353617d8d4c893b11cc24e5163809e082403e513d8c8a44f28aac7cb184d44462ce85088adb15ec2b685089e1316fc79d4e359c6a3c241028f52881f4444207514f899a2a828a6c06303f934f600a8d3ca29704e41d88ffca28f16840c950198b3a151480c51458b36173483c883aa2734874350875b244532de15a8cb683bb0e340ee86cb8d96223a83bc38d056a1a5c83b8cb68dcf1b9c89ac8a511111e162e58784a2670f547808832917b21cc45e5131879e3eba895c64b084d438e87185d4a253131c4fd50bba1761752880c3b91ec543b61c383d499f716ac2e84ba5880e1c14876461987220612114c2290c3113c61db8ba486fb0e4490442d785ae13c21b5c37d004a1a241b5826482830ee40a040d599f60352403c58d100d3d761c591009c4b08441018f5c9c23384471240cd8c5203327f6c5af1fda174280ad09b202a448671f843f1c99445e00d8128a20332140c350fd8f96095a87cc5af0b622882874d05d22c943961d5814aa01f09c405a8377201d1be616887090df143668b28a428bdb17b450550d58026002406250d38cb21842867c3370a71084e10982051eb942468488f6aa13b426c71f909d1c9914362bd856d0a193fb67f68882a17f0ac452950bb8aae0f62853c1c3214d42ce1d684e4a15f16342c78a02a15b0ddc166884c859f0034167811d19dd1c4e1d187129d13031c0ea8e891a8940fe275903e9cbb0b4472e4c7188863f1a2f8c1790be1316e62d8c70a137426c7e684371fad429e0e38260a14b426c71f909d886a391284dc43d08863f0a64cc38d19313c561d189ab16b23c52849c68900493c7678e8a08a12338c410a8fa8a10f18a43158304a0e3082410a8f5ea0db41e43b04ed58e463b52833c271143d416e3cd874a85df0e841775057991e2b2a06fc5af01bd389677a8f45040a389262dcc5b20ae082c70c505798b638ca70ec3a316b20c1c18281c31355384682b8e1d0406384282bc20f04123b9a82ac5a7092d40fe16791ac87bb18bc1ee503587560f5a815c337053917b652b85ed14c5409e6a280c6a04716342c7858b161139763848e5c9bef16342c58ab68a0b14146fb4b0f8b1a163c2c48b0e96a32d447d2501f8f96061a80acfd31fba10f47245009878e1de2800c36f06ca0c2a6ecc3c70e6237627ffc0651d193ff62d891db033126161d589848ea700fc70742f385e61d4a7fac757059a47027edcfdb1fea081c1098e189feb38341068ede9fb73c1c7a882051c650da61bb8369061531c67a08c711c452ef68098bbc9f5f172c0dc4c5380ce01a46294f378b1a162c5a24f358bda29fa5f4c58d0b162fa2798d01321dd3cb61d181771133413c44c83829e4f18042fa870c989f070c0e48c4e9e4b0e3481f4c4f8c1e17f46274f2181920e348214f1f8ba6) (ReplayFast.packedGroup 6 0x34948c99124816703bc5d98dc3045a0c042f78dbf0c2e05bc024875b06fe0db42bb83750eae028c019848516be099441e82890f6634941068c331ace00fc3398c9b011602cc0bf91a5034a4612043c75b0eae18fc6a182531b861b3c6e382891a4a0834043463f842a021e61980871acd17be5d987250c562d4c31580ef060205bc5d980490eb60dfc3ac83750ade15f40e18dc30d36371c31f86770bde1844324864d1b9e34943548c6d108209446a1829b04de08246198d670ce6021c2928c9b1b9632f428884b50e291aa60de861d07f22d7c41c91050f161c6c89e45ef81de2ecc6e1869b1b8e0c0431587250eae1aa42f78c6d090a274c35889c28d53004474e80ef1766370c34d8dc70cee18fc180861d07f201241bf836d0ade15f41328d670a4a353465e85111b9613ec1f289e311c22eda34dc75b0c8e0c4e3ab86c281df1d6c3ab831319ae03ba206c0890e8e37d2077c31306022ecc39288f1081a378407786df1a9503be4788de10eae1a6c14680ee8d37317c695861d00921d5c650905f1e0617bc4228c7520fa2d7a206c40d17661c9447887570db60a046b9440d86261034252c75b06fe0dd43ab86c301de194c14c440d82de096c2068d17042a19cc610440d82de08341058673184910260c48c6286270c4c5d983010e4a23c46f884091bca103436f8d52881b18ac4788df108fe1874024836d0ade17bc63e803316be20f43d9840d188612946548d770a4a064c665816719ce06748c244a5894e022c5fc86970161103631585ef18fa16042bb856f0afa1034116867322fe42e2204c31317661c9447886db1be10c4e5d983010e4a0c4c36888f10daa3782189c4a50eb61d640e1862b062618444e1847f09021d6c3508c790db217bc6a743138c561294024875b0eb2193435086d11a5e3404422831320fa17bc63c80330902102488384f50c421c346fa43138db2353a180cbb30e4a1d6c1898d8b0c560c041898d8b1766360c3ad87570da2335c6c9431382de0c4c69d869b1abd094e3ad862f04a61aa234dcd8707de4712189c2150416357c6158d1d00c621941894673807e226a180c6a11b1d05be5d9816f0e4a1d6c180925b1b1d0c065d9816f1b060c0436d8d8a86270c4c6cd430182de2ecc39280490eb61d640e1862b0ce60c046cd86490c2225dc34a89708ce7360c3ad875912da18443238d93094a2dba180cbb302de18ac6c1872508220c042418c650bde1b7c69d43018e2e15dc3ab857d0d3614e42a4877c82df2ecc39283f900921d6c3ac8757038605bc01b83010c3a19cc315870508fe2e0c4b8896f170a441c30888390c66191c32486d10d16381438c878a8e0b0c040b78bb30e4a1c14393d1d11acd1c16083856f0afa14443934673860205bc0838bb30e4a15bc2be86730c62144438286db0e4f372c27d8b8b0d2a2df2382cdbf1bd211fc27d8b7c8ce70c0430e816f006e2ecc39283f900921d6c3ac8757038619cc6df847f170625c44b78b85220e1a2c30888390da218cc3648de50f1644dc3278d2b1bda1c9c750467386021b6c31c83010c3a2ecc39283f900921d6c3ac8757038619cc2f78c6d0d9e12145af8dc7170625c44b78b8510721a2c308878b0c9e1c646e7467386022ecc36e8d4286032ecc392875b0602496c6e1430186022ec40b78107060232245d98725082201245738b2f09f62dc4230845f11e21efa180c16f17661c9418086730e0a2b9c597862109f623c46f087bf19452b9e083836d0ade028c240819316fa043c573470597661c94180867302de1c142408b7d0dc213ec6ab8ce51be91c160b783010ce62cbc27d8a328ce71d64318870c860305bc0838bb30e4a01242b7857d0a2218c418086730a8e15145b68b75097e2dba339c0490eae19cc34d870516e6152c5c684bf170d1c163ab871d16f2152c5c884bf17111a6e5c2871d16fd19ce318875b0d421d5c6f0917b01110c063ad87570dc21a846a783f30efd05be5d98725009215bc2be8705060205bc284869b0ce612045b6854b1702131c5bd46738d361c14180857d0ade05bc2848bb30e4a01243ab8b610ce6305c60d82f90c5e140463c8de104a231463708d4e965f37d40998c808ce713d4180841118c219cc6288ca3026618846fa46738a4a18ac024857706ea1d5c1bd857d08ba3ae45bc91ff0ce6150c02f833d16e606945b38b2f0e5633a2651c04918a204cc61f8051005a49648e94c6180921d5c5b0c47f16c11a6e3828bb30d3636fc2928d6696c32db42a5877c8d371c141808bb30afa15bc0b785090e4a01245b08dc318c2350c6518c6d02c61a6a651c48516da152c3a183ef1acd31865b086dd1b852d863178c1b238105be0b791c6969718ac5a9469b97661c9420880490bde0944315846316ee2db434d8b4a82c709440b14b5f806646d2478c75b24b505be3828bb30e4a1d6c5b0847f09022d7c315816f0d421efe31580490eb61d640e18c790bde353c47886110c9a191c69787bf1be123c64b6845d1bad05be31580490eb61d640e18c51026630fc016816f1be2191c478861098a318ac3ad86a118f12d7e240847f16be305e63081331ae52d7e1808bb30822012460d82f90c5e37d460b8b5e96c31c145d98725082201245b68b7d16c2149460bce7b08c52d865d9872517061bfc38283011af11c165d98725197a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270a206c7cb202e19e461343e7890211fc5a64381a0ba32c219ec7cb202e309c27d883a85f3100c2ce82f90a160c0637d810715e50be6201911085131d5c2e0903a850f100490084990d1209be0518b4c84a700ec23442519f06146c763420d8cf619fc14f419f838a18440cf80111cbd07be1cb86970b1a1d8a0edc2bb22d505be316916882c718745af414384223da2077c67b0d8a1a82059c41f0a71021e1cc9043196101262f391c8805b172c3be40278092070c01384bd0e4a02cc03a80871b5203bc0b18bd50cb201c486986130c62050c7978287231a422c234852d0db6362c6f48de5194237b41fb802d08fe441c33b863d09561bbc85b89c110ed050e04381630a2601c432c8da9016601d401384bd06ea0dec0a1918d211611a4297852d0a8e338419e81671986011417c91b90849058e07780871b5202cc013804902c61b6c6c58d4b1a5600b430e847f089e441a0b1c0ef010e36a40598075004e12f439280490386050c6c58d2b005a187423f81bd220e20e46b791d11bd2076c6f2816f0c82058a0edc3ff0eb61d643ab865120be18420b7cca11a560dfc1ba8de5054609dc2558bc082c7362c30e83f7097a01ac0b18de50cee1e2c3778ded0caa47841f34163851a1b320a1c0ef0db6009a077c0871b520ffc059802700921d6c3ac81c3028603bc6c78de1005a120463c804302c637c432886110c6237d40f78d2f041a013c3708d4f04a2076c03e87a720fa05ba0f7c0ef010e058c6f88da91bc2009c0388f2f18a1058e07780871b5237840e181631a5e434c3188df51bae01c432c908b0a5a0a220b1c0ef004e050c6c7848118f2021c6d48de1016600b425e87250092083479486d7194a455c6a74143810e009c25e872506fe0dd40e181431b1e0c0431782530d5a434c69d8163053634741378b568287021c6d48027097a1c940a180b3005a01d40438da9004e12f40f784690e4a1d5c87b88390d9210345c288f1081a021c05983811a5e18ec02781ed061e1c7c3a280888703021c0e190d30c620e02206c087004e12f4392816304a635cc8e88381a3c21032144c747011107be0438da90166009c25e872500922db40b182531bc208348c68d2e82c7058c0438da90166070c6a58d4f041a18bc8698d1682c7021c6d480b3004e12f43928215028723c46f04087816601d401384bd0e4a021c0248d7f0286369c23181631b5604cc1298c691a7e120410a8b6c82c7021c6bf81431b4e185c01384bd016601d423183f70e4a01243ad875708fe3c8c5f589bd16da20e410a820d1a7e358c69091d1051236cc6d786770c6a33120a1c087004e18ac0a18dab0da2444c6d74143804e12f43928b4a8167021c0598da9028634fc01384bd0e4a1b7c4788daa828702cc0438da9004e12f4392875b0eae094c6d586d103dd02ce04380b3185e369c01f814318d201fc04380ef1b5600fc02f8381192d050e0b181428703009c0438d7f08fe1d5c01990ab011620f43d980b10da208b46d7905f03bd050e01380871b4e1b8469f40ef804e12f439288f08167009c25e8725016603bc0a188f1187d058e01384bd0e4a058a180c3ff0eb61d640e18d8f1b2618bc32886108287050c5d883ff0eb616041c085770ade070c6eb8ddb0c5e1d1c7298ddc8287019401f814281df02cc1ff8027097a1c94024875b06fe1d641ba81c31bc2362c61d81330c5e094c63a90d30c22352c2408d2b0ca2379414d826f1772114c6e940b3816603ba0a1c453010503be07783ff0eb61d640e18c3b188619443088631188e1d1c62591e1186d03be36880268167019472b4027804e02cc07780870092050c6bf8da707ee187431583010a4a474465c8db307ca20e433586330c8e19243268daf1b6e348433b86ef037a1e2a0a1c0271b5235bc70080b2804f02cc0a180268603021c6b14027810e009c6d14143816638040a191b11aed050e05986cf01df021c0778d7f1b56140461783dd045a04cc63480330602369c024875711e211e40a1883d0f6645fc64b875309a21df2280c13318d200cc1808da719ca34fc024875b0eae1b5c6d788f11a8211e46908143089f44b48b1430199ca34fc31780490eb61d643ab81c3187a30bc1808d210c9a1844633891912721ac46d743018eb61d5c104804f22c61e9436487ab03df335c6d740ef80921d6c3ac81c307fe36a40778d8b1bc204cc3178ce518ea434c3088d4b006634ac31986511bca09bc18081ef18750c06104804f16d2458a077c75b0eae00c40778ce5004e375a0f7c44f1ffd05be1f28cc705f235ca077c3ff0eb616041c085770ade070c07791970dae18bc729919b1c0a47440f740ef87fe1d6c2c083810aee15bc0e18d4f0c5e394c6ad8c13237502ce0438d9f1b5236fc3938dcb0e8e373c8f08dba810f2ecc392816f060203bc2f78dbf010e372c33980b30a0231b4021871103be359c17c8cbd23ba20e488286391a860854105863f186518e6024875722ae326c772905f1b8d14065d9872502de0c0407785ef1b7e021c6e586730166370c31c83f900921a6c28082f91acd1a6e30b8b5f216e12146e5856f0afa32f428884fb174e27145fe86910dfa21da339c2530ce502ce5d980ef0bde36fc6e180b30d9e371a059c0ef17661c940b785ef1b7e021c6e580b318da0944339cd43042a082c6198d670c7f) (ReplayFast.packedGroup 6 0x1b8c2e688e7122a1d1c2ad80ab05410ae615c89930d32273a200c4011bf100460088401003e031424f428998ce0a2404184930aa20a240bb87570b4a40ec2e2854e89270ffc63382890c35100e63387570ce605dc144849308061b14347440398ce1d5c0bb84030b4a1a3e3b9903a88071a3c30485fb0d42319c0418289074a182430186c705761d5c0bb854d0b8a100a362c5a709b1124e633867305121e1a201c403031e41321ffc6030bf60ffc00c8011092519ce33988e68d6f172c3c346a98bce020a34dc6e70ba91a4680f88848a03009c13044938cd637ca041c33d0d22020c0dc4491872a08d40c340838d22020c19e86090c061a6c33986c718ce124428081b089230cf449589490b5a12f4249849112a245d41f3893c86370e5418d469b867a136404146918c12180c3618083067a186e3ab84d90ee6186a041c6030bf60ffc041866b08bd1a3e20085a70186126233fc2bb02c519e61c685288b9f163c2e746778b1a452a33ac4c7123119ce01a89328cdf133448746418996453a31fc3ff0c7e3f2421a843d887a38f231fc3ff1f8202a47ea463582763ff2319c5d1071a1b2a310c4bf0ba514060bc85008287050c7d1461d9d2e22122e7c5cf10b60df230dc1770b4e40ea30bc58f0b1625122edc8830ba91496260846d0ce914063ab8c8682db05b4870882f07a91356260912689773f443a644b9871a262a20bc39b082d11f637f8f24862f1c8c18b44659df63bb41048e14889f146c7694419a082061220bc2cd068a0c1a20ac38d180d1036166834507760ce21fac3b71fd90cf6301833d0bf619aa144c1770b420a221f3c2bb20dd0e060d6877e867b0ffc04185e908bd020e041890e85f316fc29c42b98d2a1a5c4c342878422080c7af425184a23dd20e9c5bf0a7503e611880f90831058e1de912281f3202415c408382c60ffc04180f9213506ee2e28584833f00e40e9408387fe10c430185fb214a19a4726404b92661a5c47b4035806a020c2f383ff033e14942f4804a833f0ffc2f486b681f310c430185fb0cd102a62218c54810700d421880190022020c07c8035015210c430185fb07fe06ec71e8e43086a067a0ddc4310c0617ec1ff81bb086610fc3378e46837710c430185fb07fe38ec21c866f1c8102a607c80350862180c2fd83ff037602a444285d5088210ec222866f1f8902a601a87cb202e02a405a8cb101461a2424d807b12e106ee01a807b12e902a601a84310c0617ec1ff84fb01523f0421e819f8cde3f2207cc0f9125506461c08c2682c710c40b14109a1d210b207cc109097a06442ea88850f96405c07c4191806a10c426a416380320044040413d837e07043c84109897a24ac047c0a50ba900de15790c2806b00dc01a808f0a0100d62f385e1002205fc00f890f050e031c1f3813d0212245401a8485185a32c209ec08f123d042620084030322176c737408f921e023c2a582f8811f24ac01bc3e70baa023c01b8035110a1f2c80b833d01f3309c05a883b1962041c05186fb0d12349c48f408f806a023c44280a98f96405c05a84851961023e1f385d4806f0f9c2ea88df006a0f9c487859b02e21d3c1fa8883110a221c42c886b0f96405c19e879b184e02d441d8cb1138e00dc0b18621081a20e441e85470f661bf44e581090b56270c09e80b10116023c25c84bb10461b3c28b874a814b43f4442403587ce185c4958633014618741f385fb0802183401a80a5138643c4386844f13a902961f3861712561874051803507fe3f0448783990b360fd42d685d3110a223c3e59017106a309c41d8cb11ce620dc017861b0dfa1a2424d88df138e268c20685471396042420a84170152261c05286910f2502a624d8d811b0625c47c983f1069a26cc81783d90556265201ac3e70c2e24ac2ea83e70c2e24ac05380ab015218741cc859b02e21d3c44188850f96405c613883b196239cc41b861b0dfa11f4347891907fe3f046c08d830c12180c2fd83f50c1a16b441180f9006a01640cf8f59037a01743228792806b03e40dd80350fbe1e2420b84648c3b187431a463d8d6a18e615690488c6b0f9c30b892b0c6702d4318c7cb110a175230ec3e70c2e24ac31880a30c3a24541cc859b230e14a434a855b0ff118762008df91232187448f463187ce166c30485fb0d1232c4350877d119e12443ab88570ba616a42d885ad207605e44af461d8dfe16b48a246178bd2360c6c085248bdf041c613444f8dfe3f2a143c4d1050d0f9e4878c8f123e0f9c227854b1255140664789de889f0f9c2cd8501097e13ec442844f0a8e323c4ea450187ce166c2f78885191e140209ec0a50d221e243c5813d082e1c8429145ef897a1f2c05a80a3202e32c4344849b122914062e8844f0b5a151c4ea444f8a0217421f3c44f0c1a17ec17c870d097a0a1c48f89150dfe0f9c6cb8d950a49113e25e83ff08be113c2f788b50f82196c2308075191e277c30b810702d9185e28786138df61d32143c59f050d17be25e87cb202e103427d80b51962028c344849b138e273419e8d871b0a14962ee85e12075113e25e8525089e22143e59017081a13ec05a8cb101461a2424d8257138d149625e83ff08be196c23084030b52140490f853902621c5c03a87c702d514062d685ab13b113ee1cc87cb202e302405a444f8b361742212c4c70996)) (q (ReplayFast.packedGroup 6 0x40bc668904f1d3e127c18b8b230d8a182433d8840893f075431783bd1d06182433d86470d490c5e1cd822104be019c72b8055077a0e6c827822104be0754591902f00ce33443628e9f0c5e0b7c18b87f10a2617fc393883d08ce424424f47278ef61c9640586a0893f20f4068901516f22d9c2568b14862f01541de839b209e088412f81d5164640bc0338cd10d8a40b474f862f058e1f9c3048c5b0e4a1aa492b815b0fbd019e1cd822104be07541de8055205a3a7c31782c7205e1f9c82782df164631cc2b887270eee19ec24f86a90d8a019c35292570c8e316c41e88410a7e119c18b9015162921061cd82df1d3e088412f862f0d42179c405483d8bd21364405c87b03611c9e24680690c11125e8e691130c110bb662d87de85bf088402a839b077a0b7c4b9836b07050b7e1de82210e4e40341cd805505da0e0c0bc818905be125a2b8c06b00e20a6224bc2210e4e40341cd83bd00aa0bb41c185711016160c24b480b877a0884393900d07360154176838302fa0624744480990122c52393c0550d12009481783bd0312088439385f50d3e462414c80c70e511006405840119e63bba405cd491e0e0854706480996f22ddc6c88ae48e4f0ef402a8689004a40b4163902f04420e6c3f3904f00822c8c06a825d0cf6062435286a9094a1c94327864702c60ffc36287270fbe179c0d847df877a14fc5038317983a2dac18b8b8e80ab0e6c1bd8759004e0c1402a85010c5a1c341cd837b004e0c0c1de837f00aa097c0c48d45060a140431681070df600e43ad87590eae141c08e80d5094a1df40d585e905021f7c5798961183a279a3efc93b183a254a140c4790e4a191c22f405587360dec0138303020e0c1437d875b06fe1d641de8e8d035a33fc3ef870d024a0474140805513da2bcc52847df86f60e6c01383051d1a06b418190870e161f7a140c28101aa129414c47df80721d5c456877d0bd2318c23440c78026002406347d1991606623e3c59d2106152c2bd850a8f871d3c2c987f68f7f16ac38a47b389de053c29e472f8e661cbc23c45578aae17423d5c3ad1ec61f4400c47a59846003487f4793871a41fa3bbc2210532413424f825e88330e2c20c80188ea7041c8aa4745870e166c6e041ed996a06620c0c7cb202e309c8198760809f0e2c6428c76805700ac102804f030207b237ac6490dea11e239ec4c111811c9e04a804100210f761ee849a885301ac21447258cf6194423c4719871a0adc81a47158b121742388c38d10151c16812841486c716fc3e140998cfa026423b401180220d8a37ec0111c391bbe0088b588ddb004478a46e780222262367c0111e591b3600889aa8d93004466a46bf80221afa362c01111711aa60088b468d4b004444b46a38022211a347c01111a919d600886ec81ab004406a404d80220132339c0111191184600892048c1b0044847456f80224522252c011226d11e6008861080470044011442b8b1a16bc306428180823ce201cc8ad007108ee2c98ba4807300e46b54235846a1a5c34a8b9a846b2f6434c8b9e8467189c3514055804e01546788c5d0476353a118cbf5160a323c5f740ef8c9a306201cce01007101260138211041633b201cc03901de01246a340ef8eae0a02039c211040634aa02ac02700aa08d46854055846608c463c40398ce219d433982a5004e1b8402c821100721b5c6e340399b06009c02c875b0eae12946198443007208b43538e0b19fe11e41358dcb085620e436480730add00e6221802700b200e43ad875700aa220423c87df01de1a84364826b0c5a01cc6e5856f8e8e1a92252c4a5004e0dfc2c0836d0ade1a3a252d1e900be1292347c49915c519ce33886730dba1a3a352cdcf0e7a3492347c6710ceb01246e946739b861b846f04235846a315a337c4e70a8a1422334c01107860884166902f164605f41b58d450046314c6d0463f878233da318c7770e75127e008862f119112160069170867b00446ec86be85430a8419e8e6f08fe39b219ec483090a3f1a150cfdf1ce212047e7404b89e2404444f401f8716301a008c33d0b9600443c34019871636e2008c011034e19ca008c04b054224ac0088019003e23b433a891901d2123447e849f076a45bc49945fb877617ea30dc3452189185e1db91768c130ef415d90628c073c0446745fb868a3caa025c8f7054224ac02584bd0baa221480b81ef126510961dc814a88030fcc1f88f6c87ff45e4200821104063d4215cd089106d012e1ff890f00960a8449586030bf619bc334863e80970ae4025801923d1012e025849a872b0e5463b43ef87e23e9215cc6170c1217ec352842500220ae47f58fe71f4a0fbc36b8f7a8c2f17ec301866a884b0a84212892a8c1b1e643b1450186fe14022efc439088a38ea24fc8fd01b223b2249c20f0406084470f44039dbe3bbc1048e0c88033d041038f6c867b24ac150c5e706790a261d984e4810718c41be40359dba467a008c6a9125619d414480350806319c04187730022177c3c340118eae40ec00182b902ee0042144c403009718242fd86a2806b319c20180350ef617ec306870d0c121a8c495876f0d5a012c04485d511122294371874707e23ef201ac28918ce1dbc3bd84030c1217ec351892b0d5a34d420082b901120a844c9803512790a8630b893303de233446788a510ae) (ReplayFast.packedGroup 6 0x4a623288e30bfa003c010860f0392070c094870d0f7121061c581c903860f543ef882d0df61f2c613810720320bbc3dcc89906151d961d583ad074e25844f38765135919ce37d86728bdf1194471838b001e00842f787b9020e049c17a88410e6e0c544d6872712c204e400f87d1105a154c6aa47b9916a27841e785fd0c1e406438782f70efe0e2c39b8315135a1c9c4b081390f721f4245ac595021e013c20c83a713ce1cdc4d645ef88ca238c2fe800f0042183c2f788ad8e1e049c80c82ee8bdf0e2c0e481c3112e1cdc44c83150e4e0f543ef882d0df61f2c2f7830a91330e8417a82f72032216c647898c912f0f3c3bf484193ce006441588d321ba16e44ed44e587422192232c84111c624bc23283151afa13941d088fe89cb0f3c16283cf09ca18142fe81c5001e005c0e1866b00fe31bc477446588ca166c1c5889711a21d840ed83ab131637044d34897871620d43e9923b184e04344ad4465838e070c44c8c27016a041c05188970df620ec468883508ca0f641d082a504bd22663e988d119621a243e5882d038e070c23283d9054a403244bc88108cb11941d5895710b70ad42da887c88cb166c1c583d5105a405c42d898b20ee255a177c46505de2bca440c1c90386481a43bc315035d1d4e37d882d0ea60c22432c1c903860c14180830290b721f44c74845875a0e2c2cd8844908f0eb41c581c90386166c3ef8bc7083121163ef8d0d0831210647189350f56248a41ec92f1ca2246a405d07919f50b5616a83571b9920262d890ee8fc316345e247df99220f523dcc5bb13b51dde3918748862b05e418a476d8272320a3b2c3c5038a07240ab87b88e4f0eac1d3895c8e4b16c4352c58d0ba11a464d4811113c119ce08390188cd316bc3b645e18e923f441ec45798746451a2b8c58d1e490c563ab83cd209d0bbe17783151349155e298854e8a0f0f547e8874a89cb241c15a88f2808f0f8c02343798e02266a0edc70112b501ce38089a0808f011c03981db0bfa183c38781c306f223fc68881cd11dd076e0e180730bfa183c023870f03b634446ab81c51a66080c4b244cd8c0a17f433544ad8e3e26b2039c04706da07240e183f1060a0c0c62785071ad501260e281c30092352c67882071a2d01260e281c3009201cc683404787d6071c0e480470705129623289a90e062782232c7010dfe269218bc465062e3d241028e2884173b9c1058f32893f100c24bce23040a3d02023c00f002e00740bb80c5008d12560e381c9073a429c849838286f324bc38088fe862f083c1018e20862b04344a5430787560eb44b142d585aa101a177c10f022224fa176c2b7201502be0578f1a85bf0e446e042d591a220d487642899056154c86d425d8aae0f620edc97d0e0226420b1c98507b105061e18221053e05dc1d2838305a60b543bb80b7017a008a073c4c11e25019e26684c7154501568be8a470d2a2942026c06706d601541de8b2304420e6c1bc8d4501aa0b7c1838303239601346398571038619a48ad8d7b0fc2039c51a87231451039e2bc857f0a72179c930406780aa0ef459182210736413c816902f058e019c05182ed01ce40340eb804301aa1ab43548163018602ec373825d05de076c50281db215e0a240a08adc83b7163c0ed85af09ca174c1a8869083b7163c0ed90f90ba5076e44281db15ad0bbe1de82210d5a1b1414c81e300da06942d485c705de163c2e98883110a204c3e581db030e0d442728c0317ca04fc18a42efa15e27cc1448a0484bb08841de825d0d8a0a6403681a50b8e131c5618a851b4a2af212ec4c7142e27ec5608d911585058e02a83bd0442039c80681d700ce2c8c02180d50d521ab4176902f04ba058c26384cb17c62d0460a8bfa82c7088402a902f00ce0ef481680e7201a010c17782ed0b960b7c24f84d9016e1bf46398c5900da22bc0b1425d877a069c24f40e7877a0e6c16f806704ba0c2411087e70c5a015481682ed0b960c5c0738b2301aa030435085ff2159039e12e83090c5a413c591867b01ce1a8436280c303610c5e14f867305310bb61108317201a075c24b8221062e40340eb806700aa0ef4591804301aa1aa481782ed094a2a2c56a8495157e35640d388db1dee2872252c0670442403402183bd00aa40bc1cd81ad0bce17a424f80bb0dce31cc2b88466893f45440638cd0892b2b4c5458ad5157e28046ac81db11ad0bb61108317201a075c0338055077a2c8c02180d50d5240b41cd82c7205e1f9c176849f05fe383c24a449f877a0e6c11087e700aa40bc81682c700ce0c5c80681d71646010c06a86a905da0a64668806300e2125651b87df1552136c3328fc885db08841de81ad035617842f385e922a60bb414c8cd1094a175c06342ed810a0a5c17f88af05d90c5e03383bd04420e6c3f38055209e0b7c591825d061218b418b80c30176030424a869d0dce03543528c730ae219cc354864708c6058c1ff86c5146e20242f39014862f0b7c033825d061218b437d868901460ef402a902f04422c8c350867b041a035406880bd062e06ac3bd849f0eca2b5c54684ad143d127e4f48a05083a27ca18bcad30eca2802033c055205e08841de806719a21c9c3f885ff1d3e0e6c12f862f209e127c18b85e703aa2c8c36282df0e491f7e55484c5157d1c9e1de839b0442097c03381d500aa))) (q (q (ReplayFast.packedGroup 6 0x13941bf817719c60af40d081a703521334129828300e5094e25e801d053a11dc323850504a6190211cc2cd02460e8c38985d90392010c18580bd0342069c0d485a502ee493c2818219049a08ac0798685047222722ecc7130746069c0d48177012e140e7fa878089cb47ec14c44cd894a0ca438982bd033a0bec16681a7078a2adc2c590bb054a13340e480b7012e0a6492744cd854a0e8c0918713008602f4185924f0e161c2414e86ad038642cc85f8b92894b1c4c16683a319ea351405b81c8857b2c0415e42fb834e2a7215ec0b9039108e637d871301460e8c0d381a902460b34273850319560af417d84a51f02133477a8a4315322a7411c85ab0b1a41b42e844cd8f0222dc39640f7859a03dc18544a594ca2a6c5278acd07520a9c77f8efd07aa2b54416872d0ff61c5c11e85e10396217a149c713012e048c2d2837f02ee171c3e784e70b0a1a142528293177e1e02252c87b08ed11e615b83d886570ca419591de88070fec1fe87f687c30e6440343df8b462bcc41d8107119e30a489f423b880e08ec467855910ae1c521c0c3f100990de671882051e090cf602283e08677088415140218d2a008218ac62d0cfa0072007c00f0e5d0a0600782808283003c0a04307801e0cf2008c00f00210bde00786ec83b7003c36641c9801e1b220e2c00f0d95070e00786be8253003c3624049801e19d2023c00f0c21008e007860c803b003c23c40178046003e47781c3008e071400e800f002e01fc2668c6e808f012402381288093003c00b88ef003a01fc201404791de00743028047073a072485391d90091072600e83df05ed04a647781290562241a0e3c697098e1634450418b9e1638dc1028f54824f0e9c83b40738f0234641a640218b2e1e4a00ec3f30f0e0fcc3bf80210eae0f2c00e83f3113201ca00ec02107961d5c2f383f30c0a17f400781c7002e183c0e4801d00e605dc0d486cf0d461c3c0c58127137225844d4875313ca406434884a51d61049e1f980730eae07243028021079617f430781770d46062c0e3801d002e003c367870f0352049c4c0895712fa1d4c16a8307131d049e1f982a50d2e241c47483ab108101ce093890680430fcc3bf82a51092008418a8877125e049c4328727071a0f5c415882d2026405c03985530b2e164c0ed89110a6a246a0edc1db0ebe244434480c31089076e0ed90ef06f101ce1c683d7105a405c09387931e4a1a2437d88450312030c440852900e50c5642483f30d720c541d281b880430fcc19d802103710cee1f9884902ee0e9419d878300431764010433b8eae0f1c8274021909200840d58865035225044dc84e50bdd00860e28017004207241c083c706750e061c0812710ed22660bb83a5209d21de1f9890690cb06a4093484987e60b0219dc33b06721cdc0ae48478b1a4224203437387423fd21abc38d06e643ec1ab8e98907f0e3441f83d6908b071c0e183a504cd21061b988fe892f139c2a2853c88cb16fc6b44403838a070c2018465092d20f628990ce900b03d40298788800f014c0458006895b0b4c8d443e58e021e5c256431d801a00240b0405b80b646841f2410586520c7408245e38bc6115c2a747b9872e0ad42da876285130eac65b828920ed188e311837c8287050c02c47b3871a1f5c80990171056220c72c83d70dbe174a3b6cead02ce38c2148c3c705210906153824088cb0a94232476587621db23a9c38713151c360bc8c0e815310fc05446f585522012337c1c90de9186e01e91a486c715141b145018b8e1eca247c3bb0c350dc62ce866e86270dc41894099891e02621b6c36d0a011a1e34e86868d97195c424418f82ee063a347c3a31a6d09061d482408c170dbc85644ad871e389a1e8c38707a110ae15a8e80819b189c06642f3804e0bca189c37f0d1d0bd62c68a3882ff1b2c2e8412991e605fc1ce82a5214e0bd409482a50d12009418981ad124e1a2449788ff126a0e4c215412985ea0a940e381c3073a097c061801d026a0fc40944313838e07243ab83c107050bd649782a5038e070c1ce825f0146429c3448b4d11c505fe0bf8907055e23e20bfc17f11e6071c0e182a506260bd44dc84ad0fa623446588689201a17be6be899c895b166c0e381c3016a128c051903d13390bd60e2860905ea1d5c6e8431391e6182c30281c5095a182418982f4895b05fc479860b0bfa071c0e182a5095a25020bfc8f30bde05fc1e78127037117be30585fd038e070c15288e3095b0e94853825f01861a8224ac3cb070511960e281c305fb100c101820f1c310bde24a804685eb0ef415d849485df0bf41a44185871616640c241298392070c1d08302824f179c23288e3024e24bc09482ef038a07240e1884510ca0bd41b2833b0e6e24d217ac1c305ea216c4bf42f587160e9c60387530fbd0bbe497846511c617f400780210c1e22b2094c92f08ca238c2fe800f0042183c456892f024e1394471412788ca238c2fe800f0042183c094870f024e406417782f4825304a490842f58eca013c4f0412991c6119409482f5126a0c5444c892e85eb0eb400c804f105a405c256884705ea0bdc80c883c895b1c5c25689e102ae3aaa183d019131904a6497846511c617f400780210c1e22b44718465125e21042f785bf079e04a4273853d060e226443b4307874e0eb41838157135d) (ReplayFast.packedGroup 6 0x15a654c900b15790bb617683fb949a21f446288d3216a2af206fc3b910523ff406f83fb15110bb651a850515320e2c1768abc8a0b0aec02684e5868a1392281c2b71469139620e8a88894b2b3c2528a77071a0eac790923b158a20b429a9017099b14a455944a5871a48ec415882d2026203480b84a4897f16ec55e44a5874a0e4c380883721f6165c3448ab3018621ec0838abd05ca227c0e58a630442099a1abca7715321c041c98a35094a166c2cb89ff15660adc1708a4d018621ec1d2810707b20d5c4168689101a14640e582e4894b20dc468883508f112660d489fe892f29dc6be89ff105a22146e48725153210be0d68acc87fb1f5c46b82e91a620fee38b81310bf50c860d58acc8507195421741e9926207a4141858f07fa0fec3a78171064239da232c7370bf510be845842f083301ac03c4403878e1cc43bc42878e5a139c2e48079050e14f21fcc3ab1e410fde2e3804703490f7e05c80bf002d0f162b6849886b71a5c3dc42bd8b8a139c1e680470e5a069475582878a86151c17f428391ca24c40f482bd03d216341418909071a0a1c190c5ad122d0466277814f0232460215ec5b102e60fec1fe874f0b1a1fdc44286a4852716344058836850f0ff41fd817f06b60d7473b416d870e05b2141c1a711d507a60f4892884df056419f41e983d209bc4864279a02e1f2c6138673107509be48b84c50bce0fdc2f48fc684a716fc24b416d822205b20f4c1e909a212f412983f707f6244c498838d0b2e09ba0f4c1e9126109be34a87f90a51082e1ef86fb112a15b4344826f21e107a6129838d03d223ac13c8937075a0a0c0d488e50b36082c48e859d0f56249420c87df09ce40ca105c20b04a50a0e129854b0416247213cc1e911d609e40d488e484f307a4475875702f2094c1c68279123a152c6be890110b623d414187df010e1bec3448695112a244a141c3a70752240c81788fa84f331ec3e988d10191094e48481ab03d223aa11cc6ff223507a64988283047207a210cc123203107a614182bd035a0f3c0f4829302e6086413c894d0bce0a1c64e8131129e16fc8c5871704a60ba215ec28312120eac1c687d10bba05cc15e83fb07fa1f0c2f3813b05f620ac49b89251dc2247215ec82d05f50aae41582fa83d30a4c3a785e702e60ff41fd810703d20af415587d7202e1f0c201859706420e341bfc3ab0fa10c864a189b5064226c4268908d0186143c2bd89830df6265c1cb897a857b07a414983cf035a0864143cb5d0d62251a0f4c2930bce0a1c1f885e702ce04ec098810702e60af41bf89bb136e0f140f489b4878b16fc80c84e723161bec192871711661d221bfc74f0bce05cc1fe83fb071a48ec415882d11a6208c3e185870b2e24741bf83f707f2480c846894f1f8638fc27580b9017e019400b42bd827604c4083874f0bce05cc1fe83fb057a1f0c201859706420e3491d882b0bce234c48e87c706ff27444e4846521b90c864da87c713610af609d8131020e235c41682fb137626dc15e82e90b7e044438b918b13690bee1c6923a857b250c2bc899e85271d3c2f3817307fa0fec2cd839910461fdc3e4882b118a1f5c6138c770ec2041c37d8293055604ec91d89b5203226da155cd3103320eac4dd429387e20a1e1fb8f9485070a0c2dd891685071dec48485c10bce0e341d5898b1e421f44492891d026204e48c58737120509e63a783f707fa0fec2c986ff0641094e3a7817311ae100c2cd88e4847316ec2de89dc84571a54658421992861dec4aa420b87ee0ff437f8593223603220fbc723076205240b241e98b260fdc1fe83fb0e9e1bfc6fd856881e70e6c89d4073831239d40964069850e082a021c3c5059a0e8c0bb85a502461c4c0d481a700e603cc11c924f207e2d2405e80b7002e07a403481f7034a15dc02141e9878a0b349278b49068607a43a180438be2010c3858709003903ce0d481a707460b3409187130b4a0f140bb8ce30e8617c481780430e161c2400e81e901e61e020f4c7350f0103de326801c812f1c4c09183a319ea09241814043812e0f14166830b008609240e480f70a2240fc2fb8573002e08ac07281a481e71cb40e180f280e707a403983a3059a048c38981a7035205dc5158253110a221c3fd879b0a06086418586fb2339086610c80a30396092452183970479094e0d381e900e606a454d858d074605dc67d85d1153216bc1498ff5153d07a60bb83a30352069c28182530746048c38981a900e60f6441687fb202e0e3416681a7012e0a4c56681e915aa09e418586fb0e161c242f087610e2e165c3968ab50d06070c061822a84f3086405181cb049208f4527425382ee0e8c0918713035201cc1ec882d0ff6405c4198857071a0b3405181a7078a16343f08cfb0df6426418581cb05e608641248293047a2932039c1a907460b34091871315a601cc17d80a31472094c53382ab07b242ec415882d105e234c3ff87fb0f360a0c13c80d100f21f3c56b8c39159d0a0e0d48ad3024621ec55b84bf158109e615583a914a23bfc10d823d04f2072c10386130615094e38982fb147206a45698073207e05dc5608253025202f405f8a51156e0ac425f90ba84a70f1403c87cf034a2b5c567857703d240bc1588a5080e70f140ce84a506521c4c2ec81c9017a0b3409183a300860c2c38587090472)) (q (ReplayFast.packedGroup 6 0x2efa3e3c739067d1f0e273850b0f720202285c03d0a151ee603080651e750806100853a8f6b175463f88868da71b4c7f045f78c1e0624256c151095901a60348ef51e8a081c7bf41e18bee07823d9c01b001a37ac1fb420580b238bc1028f4c8f430de47a74799857608841ce8f3f07cd0fa62fa83e88aff15fc3c147978f2e3df2350c3770446409a106c3bd04420e741f38265041a1a823cbc7931fce1b5c7f547938da61b747f4478b82f6428a3c4c1b107c60fda132c2650c5e097a3c1c57d1bbe0e0a2b5c58d0b162f0a052c0a50e2915062b585408f0305640a8856e8ed30e9c1d48a568e5f1dbc39747438e163372398c4e70a7201bc8c5472f8d0e003a296c737067d0c0666f83011a050bfe29682fe822b29b454b89f5022a2a72393c0c109351bb61c6838b14051bae76084948d9f05ec65d456f8ade09ce05d8016821b09cc4fe810d14e91b3626384cb155d1b2e2d885ad142d1b2652c889f152912563ab822109291b167178f4d04123da235fc5f50bf217dc16c90f48d7716c478f42ff8e5a0bfc03c46a38d0237ba34ec15902a2005a1a1c3cd0b8a2efc39b87cf02ae096e12d83428d23299c0258ac0880f28642038a0c8ceb2b04539823b15750d0e16683428ce71a7c34e801c8adf15bc00b46658b1a162456446438d3e2d6a27fc6ff09fd19060138c30887b3f24054843d1f8108ee088823a8c4b3ad4284456f8ade0282015c6250055183e05b860e83f73fec0fd863e8b9b16342d686b50b9a44d4824448b8146122a31ec42108c118b6210853a80d701ac00b461f802a0024096461d8fda31ea309c4d10a961182308c5e9093512a60f884a887230e4414c460f817a005a24bc4eb092d183608881688c0b1ad407345fd983e23622f9c5f91e2117be3e5900e8bc313442a588948bb3164c72c426384c620b22bcc7592191093e1e58757044221ec06183a502ee093c13385f90fce15de02281e0849f05dc1d280c310f60e0c12782668a1b179c28641e983d22012003c1e9000d15ce0f487888adb07a4449456983d217ca2aec1e90f151416330874a8a07117c32a878e89cb1aec3b48643096d1336024872c838f0e5c0e344bf8726461a252cd5d110906561a281948933163430e8724885f163421543218dfe1e5c728419f9ea2311433586270c5218ac7a98f571e963b7c34a87010dfe067a176c6630dd5037e33187a12331021e2dd86b501b2227c3ed80e6806f037c50d842f06422a6417683cd0eae021c2af855d0aa605e4567838d093227fc25280371499129656783211532021c2a9835a8933037c50d81a905d910be56880870b722af2190c0df143606ac176c087159a16b455e421f873a3fd41a2804903ae231a043c0df14360bb45668499159e1d3c1768acd01be286c0bc81710b360e641908a9910b629342178ad10eae0f3401bcabd006e298c6be8a77205e40b454482c7003e0e9c415882d010e3d743f487cb0d2a1a2c046821f184e1ed401780b0806f166c1d482af006e1e4c41688310d2a1f2c4528ab3184e02d412b810701462b143e38a35154e13143329004885f0eb455e8ba31f7d0c8606f8a1b05da0c821f0c4c7055e42ea1c8c0ff07210bb656783e115320e342c682ed07f62b142e8838d01be286c442888f202e20d441b8c0714ee010c544442b8f3220da1f0c3e105d90fee73990790e290f8606f81a714350e46036816085db42bc4ff8acf0722293455e83db098e2214444888f07c21f2c45288350d1202d40518a3505da11e454c42ed87ce18f4531427f898e45d206fc4bf159e0bb41fd8acd01be12940d68a9881bf27fc06f8a99157a0eac176842b033606640298399045a248406982b104fd10ae1cc8c8a81bf1dec06f43fb959e10ac4ff817707f6298c2c682ed01be1d5c392914b110a2a2480b902f106e29da215c2ed159e1634116892108562a641d587b3200e066c55e80530b1a0f6c06982b1110910ae1fd8a630b1a0bb41ce82bb1aba4432158c7cb202e0ac21fdcabd07130ed426380d922dd0bb65678a4d085e2a641c483ab05da0fec5668cb70d2e41dc4168593202e2b143af86fb085629dc09185e70a1d10be17681ad159a0fee2d88a4d07232b3c34b8397100e131c55e42ed93fe293456782ed15320d5e2cd83ab20ed0bb65268acf13fe037c176877b15990bb643e88cf10ae166c1ed8abc81bf2b4406f8a6300962af2158c1e90732166c61381870a5203d40178e86832b0e6c166827107f9037e56880df159e0d5c5268391032a0ac453b81ad159a16341764391832a0ad454c856d085d0d5e5678ad101be0654152839114ee0e4c1ab8221077a2d54462852915660fec0d6858d15990e462828356832b06541abc50315310ac654c82b1146906564ff8acf1b2229341598a3481bf037c0ca8357159d06560ca842f01be2b3c1c88ad0892f046c84643fb877a088415d861f16aa1a2465343918b1a29dc176c837202e125a0cac0df14ee2b444ff83910ad227fc5688acf1b220fea06fcad105da037c5668acf0b7a0ee40d68a9919320e3468d882b105a2a2480988d3202e0f0c1668d310ed604c438b834303e23c845628713207e0f7c26640df85da2b440ca85cb036e1414272841d01be2a242c482cd19ea2b122b6c505149a07bc462901720260ff46058a8885db2b444ff82ed159d) (q (ReplayFast.packedGroup 6 0x1d5c1d082cd02ee0e0c1118b49068a047c10f86fd0bf601b48624243840e1acc01683a1068a162c2d585d1110a405c16683c70eae000c2e584bf0f2617242f886a10bc6091c121830506061bec86b82a1097a3bac53387831471178e1a280030f6e27bc26585e313d51ede2c585ab0ba222141d0800303f6299c26585e314711e4e83389e8897f16ac2c586350d0a0d448c38a66840f00b42c580030f261e2410386b30b5629b425f8a9c840f1d5c0a0803701a216ac2e88883110a404c80b84b3034e081a3c9c0030f121e4c01b8a6d05262a723c9c58b034e000c01b82258b5617444429017040e1a141124789800600dc2c585ab0ba2221480b87cb0f1227c41158a7a8f130df41498a028f07221c3cd8889114a198c31c875597561d2a288c5a50a211aee3c5812c8b9f173c50184bf13e1173e2e78d5d14f51ace00180368bc70ab43318f691ed6178c7b64685876a18d233fc6b116b903d61d587b68007000c55780f5156d19ee7df8aae8ceb1c94321d07903dd0f8e2518a7080071b341f180030c83172c65643e38026172c0dc85cb09b21a9c1f185d5110a1f2c80b83ef885a459450143e387c62bbc34a83ee87c729242d683e3110a405c319c22b14a1186626f8822881b069c3c2428f81e60a3c206431b8d5a1f42001c0030026132c2ea8885202e3c72001c4cb063616c42c585d311122294001869910fe122e1768a3880071d9c00986a700aa000c245431b8c320c6c44488a50026282434c84cb05da281a18dc5cb036e1b344418889114a004c18d8a530d320bb451d431ba02616c487788d3063618cc85a8a848c670fc41f98d988c63436454e4621a3f2348a30cc4cb0ba90bb615982ec8c2f0d1402645ef8d6a0aa40e3427d8552086c1da846d0d6a09f218dc31b156e0c6c55780f584fe03d22e6c39707f5150e15685cc8a5f1acc7f644018d7a3fb218dc6cd08020c6c2978a6688030c6c0098a3c86371adc20080130d4e015400180130b16122c2978ad706360aa42ea8a030d36221435690170fa22a348a581a71e3914be30191648917004c2c58a5114a617544428853202e442411591ab0dfe27b451f8a4b09ce1694389848b037512362ea88850f9610b443f8a0286bb2164809817308da12dc20885390a7e137c098882306ba06621fac3f508ed119632989d683b31c2c09281d88403080429c4407940a02ac52944018b16185a1fac68507050f8e2c58620862f0fc418b43818dbe1e4a17fc52f05fd09fe2d6827e812f0ddc04b40f3877603ca1b6c64f0c610cbe1978eb286d7004c01b404d8576013218bc3f308010a0633d8280850f0db43aa426f8b1a18ca07ac013148d001e07a800684970e840fd423b94be1acc56141fd9a1219aa086c71f13e5004e35b801305760e042e5877d03fa17145df86b70b96004c086823b09ce092a130c5472315092e3ab81b105d6063c3cc423b8efa08360ab8737050d07f610681fd021a1adc00985cb03620bac0618798841b1adc00981fd0b9604343be85c50eae139c1ce9261036212542d2820d037643343518ec10c7d07f608686b70026172c3be83bd057608845d481fd050e05544578cd083fb08843b7884c81bb009406e836a821b1adc00982bb070208ec36586b700260ef415d8221073a172c3be86750b8a131c0868177092a09bc2e5877d0d6e0e7400982bb04761b2c33a84c7021a05dc24a912f0b8a0ef4110878303fa0344246867f0ede3acc289854284771adc00982bb073a19d42d684c7034e043633285d1110a1f2c08687f71aba18620fec6650baa221480b81fd0d760d441d887611519012e4f7804b13f507ee80b81fa844b299c8d58a54840f28348d58a1e83fb101c50f41e18d560434095912f1d5d04d64148a68819b081c02c40138d6e172c1f980cd0b961df400986b707c60fc41f9839d0b8a07f40f085c50ce231142a3866b0c561f84313862904c2143c66f8223026907f61ce8a25146228e417a83db071222145039017034e46ac4f58a2703f73cf42f741e198b6021418b85470f71004e2e586b707e6004c066c77d073a17140fd8bbf0e6e194c4eb81fd044a1b1c2fd800903c1004e2e5877d019a2c5c11d88050b96498435b83e307e20fcc1ce85c5062e004c004842100c21e241fa8e8508ba0ffc232887b01863a2c320824b0935119606686b707e60fc41f1823b0b8a0c5c402842100c2172c58b801300121e241fa845d1d0a1b3486043f58b8a172c1fa84d90186190a1fac5c50d6e0fc47d087db0d990c5e72b91eb0fda0ffa066c23b0b961df435b83e307e20fcc2e28c5b188a19ac31580cd0c5244bc18b423b8d6e2894519858907ea28e4647823b13d6289c0d38a07076a452c7fe8a2902621192402c5cb0d6e0fc41f98671010a15448488a2d0cc23ea21faca2514761acc1fa47f98c1e06248d447f793e2280c42389fc8c33186453d4225844a1b1a103ce251e86081c7bc4225844a25e23e3c5c50ede150a0a0c2bb0cfe07c40a041f383e61f1a078c0f11f7d09be5df87370af20b4c0e1826507e21fdc0d8860f03e209ba3fbc7cf02ae0a5c19f420d857612340c7820c81bb1a2406e41bb8eae06ea3f6cc450fd91e86622866b0c561e82321c53f0a76190c39747ed8cd61f863138d888fbf107c324853e8fb714fc29d872f0af61a7c82a47d18b8a) (ReplayFast.packedGroup 6 0x7743c28243076e1034857852e84bb280c0f789ec8487069c50242238b02327a0eec1dd0b1e088c1db84008447163c35a84c707b6222445286391475077656183b70b1e08ec7f6417f821e2f220a6c14d207d028611180a0808705fc52a817f14ce097400980370b560774534838d0b1a1abc67d83fb14ae22145308043048627ba12ec17f14ce28f41c6858d14be16b41fd825d04de1a945308769110a010c3e5901713de12441f143e1a0f601e20bfc17f07c229ca153c36b147d07262c6858f15f905fe898817f002600dc2d580c70a6a1994157825c82ff3bfc0bf83a908fa0a9c0e48a4888fb16341e785cb07ae15c423e88330df6215c67d803700061d4c55d81c98b5a09ba0bfceff07520f3c2e58ac114a216b415380c7226605fc2618665155625ac0218d03151a072401b475389ce25ac6f141c78d6a071a37ec4c715811b362638ac28d5f16ac1d3826e8d43166c83b469b8d122c92029c0d300a60ac2329d1211c911926037815c80b73dc47b28ec51d4e3d9c02d8f72897712ec23c46338aba22a438346198fde1c1a306c345059a421c33591cd0c92123a302c4e7037517c61a987a28bc70b7420145cf8f9620b465b458b898241ca2b5c2c710bd128606c860488cb0f1c8628f2b08ca1de210ec46f0d5e1a3410e84a0837f06fc0e087e88a871ac401a44ff89c213fa288c4e1104239ca216c5b3237d09f626085bb04f90c962de81730ea21864192418187320602055c5990d3202ac216880309a913e6024877889b30b3418544bb8cc612ea267c4690c961182265d0410309122e098873704a50bce0bb83a5092908d6098825283931c8c09f85ab2006097441585552041031e0638ab7000600dc06381c9046a2a0c2c68cfb111e20d420a8a92846b08d40d380c70392000c01b8a83204633ec443879b145e1c8c8324235800600dc0e480c7150608d4245855505e63cda25fc4c70a85122e8a58a14857f0bcc2aa914a854316c418c4235827e04ec59841c98542072411a82bf00863c5c001803719f6221480b80c7156e032455842a18542031c54943e38b1a396215fc0c7000600dc55b829314e10a8611a81a7039108d667e80c7142a031c18281c9046a1acc15f82a1156e19d452342a1823e185c37d82a0857f37dc67d42a191062214809901702960d441da856b0ec22f0a11ac1c9060a031c001823505420afc00180c7060a0724150823507c62cb42458b3487c733ec4419013018e439454942a1846a2ffc5f38b4317ae16341d590ed1066215c25f4235806e37dc67d8885202e220c8098757054218d434284b306a2034455b8763052608d40a08bae857f163479b8be90ea62f62150c2bf1659090e16681d50742090a0e4cfaf20460c141e38757018e000c01b8cfb110a14ac80b91bd02f20a841cd82cd0be20f8c58481ef15da063c0fe8b4904461bec0839039160e049438581c9009217ea1f1c39b059a0d141388ab68543408c00180c7006e33ec44287cb07c60a8225fc3db17ed12361da8e9a860b0c140638ab889171d4c50a43058f0a1acc18281a7215e031c67d888311a61c748298aae860b1acc0638c9d14290bce1d8872302c90afe1498b4485432c241498afa850f076c0c9425ba1c236c2123ccf903b5031e0638225879e1ada10fc4a314f508461d085f0840f13e43638653091d07f61ce81d503670d14730418f873a07541a2909e819b0fc402640c7818e162c00180cd006e16ac2e88889114a290c265869905da28aa066c0c7019a069c35985ab0b16174444290170996123431989ec819b031c06686b281ab04fc09d8a0e819b162c2d585d1110a405c78e858b0b56174444488a5110a405c31a835100aa1d8c265848b14a1031e2c580030366063c06380cd006e29fc2d585d11106221c43590e10f3604fc3bb872312ce1bec81b851f020e2a5c26f8510819b06cc0c78faf018f00b400180c7034e162c01b85ab0ba22224452888510a6220c809817707820e843ab85cb099603342f6822116460aec02682f3050e303412f868901aa028c3d486ad099e0164371869b042228c2066c5ab0ba2221c3cd8685141e1c8c3a58663140d031e01683c107421d5c2c580030b9600dc2d585d1110a405c8de817903fa088415d804d17521c34179828704be1364366860b04d2031c10f8729019907f6001802d237a162c01b85ab0ba2221c8708885202e0fcc01b8207027e08dc2e483c1043e05a40b5810700ea0fc462d8c4503f9087e51c822b13d5081e4f9822b1519063e0d9802d0eae162c0018207043e05dc1d280370b56174444188871026438453f8a6d027e452c3068a1102d22a5c2e481070b4a064c05b8225075e296424a82bf0b0a063c23b872d0a2217fc85842258592218210fc03713ea188c53642078366081c359821f034e162c2d585d1110a405c1128a0d1b8a287a112c5ab0b1618d48a58351230e2a3210fc6b30b560aec1ce86cd0b1617442e78884840f000c3c480370b16069c11241b3805a1d5c2e58207059a087c30b902f0e1a05dc0d9421f805a0f1c2c58003043e00dc2d585d114b21a1450885c91456132c3c14243a02e1f2c60241d58eae0e842f88223078e0b340bc8b4903ae075402481c90e5a096c03c421f840e00b43598243023e1bec0d3858b0b5617444429017097e3bac50f411f878e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c84085570e161c240e1872c82ab000c0e2836b05b6006c1e48c9502aa1f3c1cd81a707e20fcc668837703bb033c6a28d391e32126a0e2c00305b6006c2e581dd01c6039426d81c5023b151c681811f023907160d382db0036172c3be834309b612f42e3808f029e07141f881ed87920fcc206845b0f41071622b845907e20fcc62d414f852e229c3f840b389ce0f2464a814f02aa171c0bc854705e2337c08f874319c61c2400e81c501650776001839b034e171c1b582db00360f240bc85cb07e21df41f9875703ba07b4664811f08ea0fda0f6c5cb05b6006c3be83c9192a05543e785c703da31246688377210d07b625e82db00360f2464a81550f9e33441bb86212122023a0eec5cb09b60b6c00d83c9192a05543e78003097a069c22b84590a62151c39686c10e52316c047ca391466023c4f5411d823a005a0b2c51308c50526037826e80070b6c00d85cb006e000c07081b8823f139c6944119898e10044fd40e18792046458081291a1e0fda04dc1491da9006e136809b026a010c063839b0a2a047c1da813b02961a1480985550b1a163c44181650baa1c5c15f83bb059a0d140f685fb091e0c0c242806d004e057400d817b0dce03840fd81dd193a2c420eec53503b907ee1dd84910ef215d412681fb1615093625e8713049a265a070c345059a0e6c2c38b0f10f6038215fc11f0d0a163415f8a8c83bb0d141668cf4823f047c50f81dd018e14d48de41dd8b1a33ec442901703de282208fc11f14321efc44188d31872288208fc0c70736287c2c68cfb110a221c29590170f3607bc0ee82cd068a09c41c4811f15be1bfc8ce8ad8823f21ec08f81070df640e450c4389859a2c8456d84ff02ee169c08380e11fe907762c68cfb110621ac28a85cb0a9a031c0af81dd07122ccc09f83f11d990e262d584e122ce071c56e41dd8b56163467d888310d6221480b81ef03ba221c870852b10f6041c1c4896716650e262c684fe83bb2c840ee8b1a81c3064c4df860701c107b608383b50b5604ec0f6426d84da00da142c2ad12b109b6142809b026a010c136802c85e3340c1788cde84db004c00185cb036249842e283c10eae0ed42d8839b0712139c664812308e6212c6f18d030fce1c2c033800f003a175431f8651110609b43e3438980260e241f143fba29629021c4c3890cea29221f1c013076a16c4103819b2026220c38a8c010dea2eb2188ca0914321b2c2e64285826a010c009828514110b660f78b18850b287c2f78a1684030a14100420781b22b020fdc89f098e479a0bfc4c7142d04d652a80430136031c8de813506d614d443d85ab02fe041c2e88885110e14ac8708db1165213fc5934135941607ec534841d026a0eec16683450962220c3928a6683f7282c103812303f600dc15f8135082e1bec16c858d14cd0b662d885d10c6a22141a890170ec2299a15fc13b057d07ee1038123141607ec681813500ce479c4044207941616c40bf914b0ba204d4441901303f600dc0a5835114ce16c433a83fb173107ee0bb875709221f420bfc58d0b122f2209acbb50cea2e5204dccfd0087026c52a8043013605fc16c839b006e069c4f790af03a204d444282cd068a09c4533417f818e0b6401b85ab034e0c440bf858d19f6220c442888710d61f2c295901721c21e6c0fd9167016a309c658883b0146041c34486fb1a4e29820fdc5c90eae0e6c1df817907c62bdc0fd820715e10f8e27084ff038e041c0fe8af082ff16ac2e4875707360efc0bc8af90b1e07444418885110e21ac29590e10f3605fc0fd8bb5040f0b340c78b490e16081c26641fb8b46071c4b3877709be041c37d81fb0b0905fe5e4817f18d6259c37d818f17690c4601b8a67147a42bc3218cfa85b3004c5338a3d04fe297a09ac13514ad010e04d804314b109ee3008d60814b1bdc16c409b8136010c188827b215e27c40638a7b06d616ac67d80a5110a29d43e59017184e02d441d8cb1020e028c37d86891a4d0f863f985688623026c141ca3f14f609fc539427b834e29b2137c283236e1cb20fdc57b1bc5077627081c7827e1c8c28f409b83ba0c441f883f30136069c1cd85c9079a0dac2d590af0ba2071c5608a39098e1e0a0e3c36b0b5642bc2e8888503f627ec25f89ea829b280c4f685ef13f5026e06385c9034e0e6c1e6875702f209ec38b83f107e61dbc857826f0b460f8401b85ab19f6220c43581c7059a03cc0a682230b0a137c28f813100f23234629809b002d071e8578cfb110621ac40985ab038d0f8623e82a9055a288a137c1a7215e0e6c2e4875702f209bc16683430bc603cc4df80371a7a33ec1f1813107c109be26182a904de134c200447d8b921d5c0bc85cb199211cc007870b19be019c23e44d38d6a3dba200cac1191e2aea137c21b140627f413789f284f71d5c0bc872d07e20fcc24882370801071e0e382a904f629020e3c5ab04f6071a261c9ed1496323c52844018b920f34200840d1462288c13f8a388923081c34180f288fb136c7b4440d98b60ffc3ca8e56880331148f841c7951a29040e38a8487c7220c442886b202e134c4fe8a4b10fa2b22188c1dd008617241e68a95098e17543c18a2a84f70ebc391813f10c2147c16384df10f109be1cb83af0e9e0fec40f8e730abe1c5c46288d1104e1cb43ff831104f5090e3918a8e83bb) (ReplayFast.packedGroup 6 0x6c02181970cd2236c46e8857106a37240da8a94832f1af411d417f82fe004c00d8043140a42bc1be87cb110a0f6c561417f82fe069c00d417f8026006c0218a9f07520e1c3669132829b16340a0c5af085504d609a831913dd04de0098b0c823f3cd450840e58d3a14f206bca8d0cf22a0a066c13701ae065a050c0a1012a37fa007c473001d031e2e2873704c1004e2e58787029a047c0668141034e0534063811f01720e7415d8013006e16ac0e485d3110a039453d41418006031c05c811f0baa22144419013029a1d5c009803705760e745068a7b03b612cc6ae80d1028227c2072cd5d01c9047e0018283018f031c0d381a31afa44a40ef40c7823e0dac063829306d607140ee86fd10f61754083825b110d047e08f86fd093205fa08fc1ef006e17140ef83c114a217544448887114a1e6c51c8663023d07be06391bd0b4e0e7c0e285d50276220c442888720261fec870814b06b20d440ef8a5114720acc0e681691a0a08f20ecc485234905360ec801b00860a4c1b581a71afa05344f741d98036010c0d1c1a71406020e37e80828037068c09a801b14f628340ec8675054d068e0d181ef00260a4c01b41ef818e004c01b8623143e299c50183b510f6041c77c41a3834607b62c691ab119e215c39283db142d077e30191aa83bb287c1508a0283b7283453d867714d507665068a7b0b1a1a120e2c293143d06ee1038a6682bb01840ae41a3943e294453386f51581068640c881b0f3a21cc64941658ede14f2059c72b016505861cd860c8257164c27f41038b2a31aa00dc2db0035029608180a4814302ec050407380e604aa0aac5b909c9053e52983351491049682d88a2823f0acc3aa86e881cb42bc2d589f10572280a071c4071571033e32a922e8173131c53940b38bfa0912057c583044501a61ef8192805b0ad41598a2a8007000c2e581b7005a0b6c066801a805b00b4063405b8bae1b0a016c2db003600b42e58003036e49840d8871302460e6c1de83f107e61df4034803701722c046558097015e0b443778c7304ea057c0aa9153019e1c2c684850f18b6153c289805b01aa381c10a8ece80b710c402d40698b46139c0dd8de308e61c2c384800f038618fa016c0030b961ae42e5800303622c040db839b07e2498401682db003601a4057c2cd1fea33bc1138291048d01a605985cb000606c4580802d036e0fc408f803702aa01a444d90911d3a0392034c003005a172c0db83f10166047c01b815502be06c458082db00360f2c07180690a2647540fa90911d3a19ac7b587e5015e053a034c003005a172c0db83f10166047c01b815503622c041cd82db00360f2c14e82990ee60ddc3478cef024a041c7b5806920e212f43da41558b560bd40b285d0823f172c00181b1160206dc1f8839b05b6006c1e585c502aa047c44d9091188a3a743f88e10823f06845808d0f02c2047a0d0c0850ce242420b0c5c50796144c0b091d501c614fc84881f50ede182c092411f8b8a0f2c14e82990ede0ddc677812503b642442108c110a7d02ce01682db00360f2c2e58003036206dc1f885510a9a17140d08b0102aa02cc44d8c5b023e0c5a0d0c1d9189102ce0aa81a30166199415983fa816700b42e58003036e06c41f8854d02aa2c042a881a123aa077405984bd0baa22143fd81a30b6205cc1cd81610a263a3c33283fb038a19d456041dda39a076622b8d090c4e149a0e2c3f1062e072c0ef862f1ece12d42578dbd0f8e137c5ad8e7701460d841aa823c8347000c1888a1e82ab000c0aa41a18b96000c0d882db003617140db83f107360f2c14c83770d1e04940d18155a23e175444188852026405c0d085b102a9068e62d83ff1d0a0f720d0c2d916250596441901302a90586036832f212a33ba0aaca2921de281a0a9c69509a9053e7278e090a36391208fcea30fe10466731849a815f083c05740e59ada3842071ccd106ee089c34782f68007000c06340cf838613a408f408f8baa131c55d40038b961e1c1f983f105b6006c067815302f2172c746828f011e40fc09481a70736000c1e4804d034600b40a781d918921034072811903a2038c442411986ee0b440e1829a811f000c28a85cb0a9a0b6c00d80cf005a17240a781a707e20464047840d1f4207b43384153833a033a08fce550df2070a067c3f10b96047c16d801b073605e42e580cf0efa3fd414883f320561cb2067c3f30006145416d801b009a0e6c06782cf02c201b40d385ab0792172c14c81a1215e0ddc2e888850efa038c2068125a10e3122071c0e301cb2bac574827f15c1033e1f885cb023e0b6c00d804d019e0e6c07282cd034e0772072c2db0036000c28a83f3009a0e6c1e481a701c9033e1f885cb019e047e03c877c819f000c25e85d5110a14ac16d801b07e6013428a85cb0a9a0e6c1e481a701ca0b343068153019e18848488d39146627ac37d90af18d5039618e80cf06ee0e42071c271147101a684883dd00d102ce1f8816518b5000e359803706d6000c16d801b0b96071405980e301ca047c08e806701c6039408e84e70efa0d0c0aa80850ce2053c21e8125145905562e382ff061a195472d412587e20fcc362411f834e04642ea88850f96405c12e84c303de0e5456440b380060e6c16d801b0b960554059877d0b46139c1e48c9502f206ec23a83f7024a)) (q (ReplayFast.packedGroup 6 0x6740e28179148a2ab40d4875713ee2c0c55581710e9e35f4537902f0e1a2a0416383a7082a20ac41687e90f96405c05a8c270cf232c4017808d0d1635d405841b18d121bec2f4850d218d067e80982aa833b28b41d684791056234c7df8aa2831f16f41dc901311a634c43b5910102621c5c129803682cf0e344c58a1282b70084555414f8dfe09743a4414787560e3481483d6811716dc1d58173071a1d3c13083d7105620b480981bf0f96066405a814701160ac2080c4b9006d02ce194806d0e52059c0a780b3104a0ca403681e31a26196432b90150202171c29c84e707e207140d48a91155a2a0455289f70766013a080c13102b6040429c85a90b7e07ec10a90ef0fb2205c150807682cf02148c8882508bd053e0598329029e17140368237040204040ad414f816617140a7889081674884412832903c604c40b3818f08ce067c0ce88b102ce20940c78467033e0ca40f1813103622ab40598036836306a45f08aff17ba06ac3d58bda833f0ca40368ccf066e1cb4458419d840e085405981c883230f2c887418f865213da0b3c825065210c43d2901480ff01fc042806508bd042615d839d1b3a09a431382d8815f25a488940a1836206e408481df0efa0bd402180a1020e043c10780af02ce0fc4184870b031d059e39683f10e2e0c2437d910a8213077c3be82f500860284083810f041e02bc1f98757039604240f6887d0d2e232c46687f5114a076c1f8816703b9063e3b78e5d0385059e33182ed05661b9410b84ab02ce0672084c70d05ce0132057c5c90eae0efc0bc8227015e08b40fe8003046e04240eb81dd1892198c15681e5033e0fb47a3410983fa08dc0018227073617241df829f169e0e6c1f88302815f089c1cc874f073605c40f6821b055221f434b8109118a232c466822310261e6c3fe823f0396063c00183af03221fa401b82c7015e33220c8c7770ad621820c7c39b0365028602182f503be1df40c8823d184e2bcc3448697048a1f3437d81ed21c21e6c0c7800312ce00dc18080a1038a136c28287270e2e0af217ac1df03de35f402142f18de6076a13ac59b04e9098e1cc826307a50676747819d1d890ba604f838285b704fc6da42d9a39a1822168cf890daa3e3a167cf850da23e1a15fc34903c10ae67c98f9d086e38ba153c3a51c2d0a860e4871f04290a7e11681dd03ca198c1f6819e850744e4133400787320a0c2de87510b321a541cc8543000d0a6e33584cf0ce10a5e8af82971f761b6c7da4297a2be0a5c36a8fb2852f1b448af42138d3e45b202cc0590426392c70d429387421362147c30b059a0d32142cf5b1ec2146c761426d878e13e2054c26d087a02a42ef42838b7a137213fcf991f4a1204735406f80de47d213ac6950a4a08aa136c43d04da11042198e4684db390421d8fc481eb16dc07a41039ce61bfc4658867020508463ab81d506d20842096c4e709de04b2132c701048f0e3417d837f048e20b2003c1710d2a001a130c3ab1311097640f85f11165096e2dd837e849b17d466c405ba142016a123c5531f19091602186950445090e00181dd050a089a11ec043041e31040ef4191808606440ef423b8d2a0642003c399045606445a688c5005e404c0df8199000e066a11ac3810f2e1b643708ff884133ba41048e128007000c545422780062992112c0031535088e0018ab4842b000c5ef420f80062b1a103c00317e107ee0018b3a83eb000c50e41ef800629e20f6c003149d077e0018a0083bb000c51b41db80062afa0e8c00315a907260018bf2838b000c55441b5877216f413c88d70fae0ba40cc87170469068e1cc839313e1065e2a5850e82cb1e3c210845e81cb1cdc072414f8e662eea0a6cd0301f64254626863c82830c4c14f41378eb21d6c00e405380a6066209accd30df6222c1a08fb88223194c0888fdd08823f32088c44518e1037e2538f6681a317140b240b981722e2c3808b6281731bfc3818b64811f0abc53340838b6e05cc034c74f0b261442033d1190255010e0018ad280271c7412140038006004a00dc82d003d004e02186b700ce004c00d828280cf004c53d40438026010c4f8401380ce004a00dc01b06d60aec1ce84a503a1019e6be80828027019c2c681410086004c5888043085e16b409b40679406010e32085cb1cf201a4021800300260c1400d8a6d14fa28341cf8c9d083a00dc53580670172176a034c0690086000c5068a750b1204d2034c0430006004c53e4043844a010a033c8d32026169c6968d31233e0ba406881310d5a1c5c68784a9004612b40344043832e053435b81a7143e023c0cb8111006e010c03385d51106234c8cf86b11581010e021819700260c146818cdf020e1bec1dc80df098e438c7df40df9492037c5184111993a065a021c6b7034e010a047c1a30d6d010e35b81a3032e16bc0218715011d010e44188d30086162450c90b51575010e0a7838f110e1e6c442880d1106234c0da8335143204443818042836b2aec381919d1461053e009814f1411068e0018013060a05fc00d4197832e068c0d381ec8347004c54f419780262b5a0bfc3a5044221ec06182bb04be09942bb4135866a29ca00dc01b02fd010e8a18fbe803716bc00d80430269006e320801a82ff004c5348043808605fc1db8013215e065c7f640438036069c009817f076e) (q (ReplayFast.packedGroup 6 0x9fe3bd8a5284df06ac504426b82a63f5a0d9c097090d059e0b381b284bb0adc0f741eb8b3e411a0f2c1eb21e60792079c8c701e5093e3698f7684970d9473f42338b260d6a0efc1110466126a0edc28f069d07260ef81c903b6075c71941df9f2638bc0ef8fa2839338ac0e48f968467204433e8232848b2ef4872407b80f605aa121cef31d7e1de211fc5bf0a2620f40e9416785d2161206cc27f02ce036211ec1990e9508e60a980ae8293052420c826e846f17a48d18fd284530f7c0d740498452030c1278213009108d62398232846308841e1902f0d75089e22984511fb508962d183c4844717a4088421b8312061a10bc0c3035d08561e485c315e901ae2ce84e71e7601ac2c240318ede00c2107c06523d5081e2f48042840316fc66441f58bce010a0f4c1891a7907160d4827913d906fe32e87210e95063e0c7882a833719c40e2807b1c65044e7668f9f0a363ec2064c1f51fb102d60d6804280ff01fc088409395920e545014083991e27b2033c5b70b360eac0b9838d0e9e3944033808309c2231446781130192404c0df879f0bd6066c05a809303d211ec3d7406780ce39ca0fec4d121e107ee37f8a9c819308e406441f5889e3fda0f7ca2b055a296203ec43100f907b6218841a83cb10c48a0402f889200ba0f1c447005d077e221802e83bb131401741db888200ba0ebc43f005d074621c802e839b10d401741cb886600ba0e4c445005d0716333802e83331984017415b82b60662072c5c501c903362dd80cc837316ec1ae41b7a0a244ac08841b387ea16120d8c5e901d9067611a8797033a0b3a0d3c59f0085067e2ce8042833b1e5c36a86db1f150406017834f010a04020cccfb51f461b647b641938fbe478a0c3c76d1d99060e14d81108303196432680a882230444234802e82ff1324017415b82fe056c7b4417f8dc21b5c7d3416789062d420adc6d51edd054e209802e8027004c01b41478a92010a095c1a90085040615c8e2d1c5610ec7c840038356000a03dc07b005d03b62339015005d036613f8e6508fe399a054c463015200ba050d09d005d025e202802e80871e1c001c043006e1df405080d900060d141d181771fea1cdc3e885c505221192021c0430142069c0fa8c9d03a2025c107875701b2000c1a283bb059a0e8c0bb80ed10c62314095810721323c3c79390c50bf6040427e81ec820340bc4eb40ed8b261d3c270813b0b6e05cc809886b104612cc28e84af03b5025e06c8003014205dc1d18ff5068a025a070c7050cf1000e076820f028e000a057c5230ab21482001c0af044a000c1d38043071a028406c80ed041e0f544169017105621ac38980a31cb2154c2aa8597044614d40f68241044e036405081c701c206da076c043015e08943888002815f0fc405081a703ea03b410783f30202089c05781da828f010c06c80a10d2e091429a81ec8203010c06c804d03da1a5c1cb80a10b4a048c0d381f5000604e41d881db0b7606643eb87d9202e41d43af87630df615540e39081006d03b605081a703ea000c09c83b1008603640768227009a076c0f685bb09fa1f540cc40ed81da0ab40ee40ed84d60fcc07680a10006069c0fa81390762010c0a78723006e17141e08ec50fc6090a076c1d101da02840d381f5083a000a070c0e1006d03b60e8822501da010c1128415000503b641588d305e101ae04e806a81b31e1c06c820f03de010c1c98d1503b9036606c82230142069c0fa81db0b7607bc2d2839f00860e4c3808dc50b2e231446588cd10b2203c42a84a102a6089c0518193020e0484172879903ba07340f640d983de02841f980d9044e05fc0f6804305c2077206cc1db0142069c0fa826b015f03b406c81db044e1ad40ee82ad0cc63a4c0578e9081e30e8c143408d8b46166c1cc87cb202e06040c38cb10af61a6a017c02f011a2a42058c6ff10d102360e281ab016202344fb80f11ae22aaa078ca6f142603c40e2808d13ee1dec5558195155903c60788a811426107455640f18ef60712058c1010fa623443e488d3038a051c3bd816702b603c40588aac81e302344fb877b16562cfc43e8b1d166e03c47df86171dc502c608087c920261f2c0e2808d13ee10940da80b1179d059e0b38bf482b7051c08087cb011a27dc0ad8167191e2ce40588bcc82cf051c08087cb17a202c459e415b811a08c20a3c1ab038904063e988d10f92234c0e2808d13ee1dec8228bf503562cf485a8bec81631074058408d838a06b404640b187fa2a02046c02f1521014e2739138805f06745568aab005e41ac02983a9011a2c0c1eb882d202e27dc41d883f0f9602d40518c27020e32c40e280b103622a92058c053075200bc835808d16060f5c416901713ee20ec37d87cb184e041c822883f10fa056c0e283cf17422a945e58279006e0b0c0b3824b04220d32046c1c50352284c017906b07b220ac8098053113e2a8a029ca5b005f2aac0e2808d005e08b402983ab051241dc0a381310202154c2c9882b154a404c12990ef0e6e2a02046c19d1559014e50981c5030600bc42d8aaa805f0674556802f1426014c5228aab071a48ec17982c7155620b440690170cf22a8443d80c3020e0324552871314de1c041714053805e014c4168aab14261c64516405393ee2aac017890b14262a8c0cf85bb0756014c31b402f84d6) (ReplayFast.packedGroup 6 0x1b605a87570efd00e602180390c3e02d400581f1068e01b40388009074a06a40bb803d0a9602e201ec037014e02f408940398086002c031806d016a07c41a383a50352451c2f3803c8013010c00580b5074a06a42d08009228e0a9c8ea803900e607c40368347007a152405c4073808600e430785f709de1ca411f864d0bca02a201cc51300e217da004c043001600e4004807100da187c096854503a500e602180a50b7e002c05a860f01d200e479790df0efd00e61d282210072048403940e98cae1ca439b877e814b02d407e82f30efd00f68e181868017010c00580b5069207d401e83a5044206a40bb877f203a1d5c2e08495014a061c103878b2306437c35f911302210296052815f066607e484b40bda306125201ec1f50086002c05a83a5035216840bb80bd007a00dc1a38d51197e019408986eb068e029a067c065236d00f6021800b017a0e942d085bf019e00f4096853b00ca32fa067c043001602f405a83a50442451c06791eb04b201940e9853f0afe0f2c1458c35008617a41a38296819f010c1d2914703521684675887b0b7e002c05e822102ee0a7414c832306de0dd41e587f90b0a019427690590a7d02f602181a9182102e62f28100814f00dc0af873f022501ae00c84c11461002e021800b016a0d3c1d29147016e1684153877f00d61a74296406b80860e940058177035202d42d082a7069e1dfc24a8221078615e4035833f03ea061c44d886f054501ae02182d3234a19242f485e70093118433880ec808b05fc00c402b8446010a008c043018619cc308400b808608841e183a5061e02d40d4822d069e00440058009024202f4022803d04ce00ac34f80e905460c1c3bf402b8d560d3c1f491d91fb602e47ab8f0d1f3638e47db863b0055004605a834f07860e940bb8011046245641bd83388023010c05a834f014e05dc1d280c3002200e4146806b0352046c024833f0c36192406d8671014303d402140498086030c0bb822107860e942bc80b50c9e0db4339873b0a32126c024833d0bca021412180a080d7010c2d081770b7e04b4905878103e614b4361403984423cfc826401180860d3c1e182210546226c03580fb22b200441178475040207f401c406b80860f0c19f833906f60b4c118806b019e036c33880f58bce039e0d8804281b7184c021406b808616fc2a2806a814f010c05a834f02ee08841e183a50af206a48e180db067e0ce41bd823101ea375415180a70a8a039a053c89b23860d3c06780430bce42f47d68e691f3e38c47a78fa1014e0de40e740f5808602d41d281030a323b2c07a41038086185407ac37110dd036e021861b016a0d3c06d867101ea17940e440f58086456407d861b016a06a48e1822101ce192405040db8086456407d861b016a06a48e182210a96036c073c043074a16840bb85bf025a189414140db808606a432487ac81a30bf424f40a7867a044204ece6304bd022e08886270305003e86f800f0a65015e04e80952105015600d83ef003100b6016801a809f00640278003000e285a027c3990a5223344528855118a216446986950e9e16640b8846d216a130435885b904ea414c0aa84f101ce41cc41186e3096e029c0e6851700ae036c8f981ec800f0ee400340198086015454980190ef62ae200cc019142a2adc027841d1505013e0278a7100aa2a4c05a89f90032065450a4055956e01544fc8019142a0d5c51782b701a2022c01b40d180aa27e41c58019142a48ec41683ab00863c8413c8ab080ab015455c8ab7003228541d580431e420bec0c78ab080ab013c5388043074616840bb8019142a0eac3ab85c101ea2a0c16683c7156e12e479080371562139c0b3404f80aa2a4c00c8a150086013c4fc80d11562040c55c80f515062adc25c8265091600da068c0551526006450a83ab1e422ada02ac043035a27e4027cd7d156d006602181ab03522a4c4fc804f1506006455c80d1156d006602181a913f206ac54980191056234c1d6867a809f010c0d58a93009e2ae40d489f907162174557404f874e04e455b874514e20e9c09c804f00aa2ac209cc04313f204e40d48a14827327e407acab7071a04e407a803682732adc1d380431e422ac409c824704ca1bec10c8a7081a335f453882cd02f20f3c1e3875710b6291c817815280ab2adc1e68757008606a44fc81790ef62a4c42d8a4700aa00dc0688a83205e0b340a9c1d514ba469c15783a904c503461cc83a70e46141c3318a2e80ab010c3bd8a9304f20834416801f1505006e0418a4300aa00dc0a98a53046e139c02185451dfe294400d8a0905f620ac8098a49133216ec520837f0fa204c4068401b808606a410681c513da006c52042379dfe29445258e7311a220d438882d52476290451f83431411054e0418a43075a010c0a98a0914a23c8417d818f1495054e528808314860eb40218055006e0e3479083d5149607144164103831e3722041ca510206292c02181ad0105040e0218055006e09bc021827f008606b40da89ec80ab015452180430ef6294c0818c9d1411040e02a80031485015652880550972282202ac28714a23bfc02181a913da040c525805511a220d423c8a2280ab27b45288515008620ec65886fb0d12015452481490bc2054c0ee8236850f294c87388db0fba0a1c8728a08850f010c0d487ab13d9)))) (q (q (ReplayFast.packedGroup 6 0x7d401d8039014a012201cc671000200ec050401d81724022005c009035d0006000801d162e002c03c80030efd002e01c808500763af408081550af6018c0a3800b025e117a031c039010a000400e8ebd02aa11cc0808003007613dc0fa845f0cda189c266877e8003021401c803b00c6021400e806f000211740ec91b3007602741f882c3016600da04ec06f000211740ec91b30076044c01b400188ba007401c803d00de17d431486270c5604048a688951cc647ac0008061081200dc04e873b014e08c40d7825d031a076c7b5409d80760a14089820307e20344128406f807200ec04e80a9010a01bc313810101df150475e818e80df01bc8d98ebd017f47b40aa40a986ce027604e81470109007600e8085007200ec05f83c90152000c0ca8063093609a48e781f2815302fc1e480a9003a00e408c80ef0c4e0fcc624877e81df00e4042803b00c502fe3dd81f5003a00e404e80bf01a2126c162867304d21934118877e81a3085c16240bf87e6007204ec085007200ec22f401d8072021401d801d00c707d422f401d803a00e60528084803b007401680bf00720a74077864d0786050201cce63093608d40aa402d8c4e126c73191eb00c60a7404280610c4e054c22e80310072395401b80a7005a094200ec01d04420274313872704963aea04ec01d017e1a1c07b809c817f070c01c409d8442418c14e83650139007601f862b02660074323864d11360a72059c25d04a101be8d9853e80b3081c024403b843600ec02c81e900de194432a865901660ffc1f982c300b61dfa059c0f50aea11cc2fa83f100ff1dfc136834c80e30f6481285d880df086c01d80f5020201640f480a50ce60c54037807108a6089c068807e80e303d423a80a5034e1e3c0b2911507fe0fc43bf834d069e0d0c07881ae80df03d408092210a26051c195806f24ae04d2037c0a501ea051c1958cdf0b02440c3e8877f01e60fcc0a1912f017e0b4202cc64b23b2040201dc21b014a07a40378071016600ec16280ff028e488402c40ff84360294038803b022101fe162805880770294229803b00fd02ce10780b281a30fb402c40b380e207a418b407180de07a410d80a51cfa192c22880710cd6189c0a98475016a0fc41f980c501a2010405980bf8566006a038c21b0c9601bc0f4866b08a239f405286290c4e054c2a080ff058a034403891f521aa06240c681da80e30294228862702a6150407f8e7d058a034423a80bf00e20d3205fc041017e00b416280d11d5206bc0ab834c81ff11d473e92210a2601c4020802d058a02ca038c0e50efd01be0f4821b014a069c06080bb0412192c228867302a615042eb85830b020074037922100e2144c5ea829501ca04243bf406f88a202942a081531cfa01bc07f83f107e6034207fc58101760304052877f01ca0d340688e3505860f2c07f82050da2062a037c629035611440528e7d018601bc8fa823707e2061a11bc77f029206ba118c2c3079607ca104c20f04360294104422f834e0074339849c83d3086c11780a503d2108c0fa8e57022107a610d80a5045e04cc00e862f020207d40b281e88267069c099422f814a069c325862b003a04ce23985d702660552111c87b035d086e0fa86710433021401542158a0206ba104c1f50221016602c8c6f09261b8410441e9a3d604420c3c1e9030d02ce75480b31ed5084e1038f76839b06640e642018c0e379a0fec5f91a3d07e655d8f211581074e07481d2836b19c48d2806f08c103fe23a8583014a051c01883f31d7a0b1423082550182108407f8016834b286450f81b5142104de09b817c80d704ac4fd400780d6006426081f91582285c4fd81a5000e07140538ac283f301ac00c84c11582285c0d280b50389069633c88d1106a0bea035c12b0006071400c84c1158227ec27d882d08f201aa026c0a90349009e1ce82bb0442097c01383e70d120ef43c6804c83e70b1419d82c283e3288450f804f13d107b62dc8dfc81f7069c846850b01f6005a0f5c5ff0bea1cb4136909483bf282c52c8a6707f229820ebc2af1449075610381f500ad074e076819f0f8507460ee8a30839f0abc50541cd9ebe3fc413b8e94806303b42bd91df0d0200c429d41cb8dc21b7c7f740d381a62a520e4c69115ad05f60d3817d2095071600c84c11529014e0768052836b1c4450741b194ea283453d8a6d075620fa0d6c4e70301014e0cf805280af015c7e38fc303a23f3202bc0571fa607347ee40578396075c7eb404380ae010a0d5c5e1008506a60f58042832f077c0214195842a010a0c8cf090085063e0e980428303421402141559022010a0a9d0eb008504e61098042825b065c0214121836a010a08dc253008504161b1804282070dc40214101a2da010a07ad083008503b62df804281d3151402140bd8a96010a05cc5c1008502a62e18042814f1dec02140a589a2010a039c5dd008501b62d0804280b70644021403d8086167c323866d0bae1b1a01cc0430b3e191c02d400b85f2010a004c0430b4205dc0d48221074a02d40058009007232fc01e91470c1e01b41e182d3070615f408291c080db010c394834702be086c2f28180807b010c01c8009001602d41d281a902ee45841a781f500da144c01e406d80860e94110806d007205dc005833103ea02d41a781a90012458401b92210225) (ReplayFast.packedGroup 6 0x7d400983cf001a06bc8e181090e26126c0b7853c801b01cc00983cf017e002c0528cdf1a060bbc3ab81f5163e3324273817d001a1dbc01882bd01f6022c393400d89ce1cb4397811d0c520a5a005c0bf00260f3c005800d002a1d5c3e88067002e1dc40d787b316460afa00bc72d035d0056039800d0d0e07d405280bf00260f3c00a813904da005c1178067035e0f340a48c4500ad019e005817b017e21ec1d280b301fa125200bc1f5014a18040fe878e802b002c00a80a503ea005c300908b03fa015a00bc073002602fc06186ed006e002c0bd8757034e000400b858508d627ac5188a33147205c42d98068802f01cc0618037001a1a1c05f8013079e02242fa826d002e0f2c1e680670349005e039800d017e1de46228016811302943398540802f02940fa8502801b01cc005801500260f3c0fa80bf0eae02943b78017018608548db877500ae311401e8b2321a244bc05f81f50ede005400680a5006e46dc06481b500ad005e03980bf0eae002c0fa876f0eea005c0528139045e3114023c65108bd005e16e82d716461aaa005c1f5002602fc1e780a50112005c023849b0272440c14082dd0d52002a023c01700260f3c10b4017817e07d40448775014a005c0a4804908be013402380c104e5011e05282690935005e0fa80a5025605e405f80890eea1dbc00983cf011e005c24d80f5050200c416e81570d520afa00bc0c10176005c0238b9c811f04e44b480c1017604a41fb408980e607d405280bf0eae02540be80c501121cb4065872f02721a7c060808f008e18b2065c073079a02942818149188a0124026866b23d604e2062c0730d0e07d405280bf018604e413680c501661cbc179866f0a05025605280bf0af615040aa869f018602543968088818b01cc05f826d00b602ce00983cf025606941d581df055e0f644159013113e07e204ac72f09e5023e00b856f012a06a2033c22d0026019c00986ed04c212e40dd4067879e0abc059808f00ce27ba04dc1f500260abc0e7809b14ad02fe44b8012811b2aec5608a851492164c093406f947a298403789ee81134844009406b9582216c035407b943e08cc50c4063897216dc04781bb02c5004e00980630efe004c0318a9500f6066433881dd040e07d47ee407b8026018c03d8089035e01ec0098063014a1cdc05e808d017e107c54e87d102aa11d423980b90d8e29b4004801b05c228aa05fc737028e029405f40bd828e05645ce408d8026018c03d8089011a02760a88228811b01cc009806300f6051c0d380890fa21d5c01886cf0451022610683430256045203dc1f50026018c5158001152a07f43008663006e01ec052878e80f7109c1354063814e07d4031803700f61c7400180b5193a27a41038a1f191e286404688d720a6285a031c1f507e20fcc103808900c600040b0906102b5018e03d83f107e6081c04483eb016a018c04e89eb024228e204ec003140d018e001809d143e018c4f4409d80f60ff451c82cd04e227aa044c0b503c2022466f827b04021b0c6c6815a811306643388fa880f72b5c05a8a0500f603146478d7d159629f40e98345033628ea03dc037000602d45108a05027602745658ad71afa02f453e839b059a0d1413887c100f628ea009c0130112029c10380c507e207d47d081dd1585031605a8ad7140a02f482b4089811200dc53f8723018a28441d8811f0eca3be40fb87d9152e041c26f879b025a08f2062ca9d011200dc53f8723027e03dc54b8a95025627d405e8239117a08f205ec0bd026d02260448147153a031409589f5191e04dc54b40c580e6004c54f875701122a540528a9d163e29fc50881af0b76031454b8cdf0212046c6648d03026a1bc418a8526818b43bc3eb9017081e13f4083887b1485022653f8a95011206640748a9703f62a743a68321116627d4809812b13322842044ca9503ba066433880f08027004c030c7670efd004e3b38003002602d4044813101961c7c030917301d203540cc8671018a14dc7f940d5814a0422062c0e921fe19c40734089816a1d9c001801307e20fcc10381f500c2044c04481d30ce2463462d81d11f41022600180b50ece004c030820707e6022466f81351b59018606289f300c22a1a062c41d142e28640f68a1e81131d9c00980c5023602245cb905311ae23643e5879b01aa107450c888d143d03564f98a8704ae2a32062c71702360312065ca0f0cfe2a12062c76701961c7c0628061991e2a3202fce8f01be3da2009c01301a9013602f806100990426084815e81f7018407d4137814a082a029c0e900a504d60a3819280af117c02b4133833e1812097c0bd092d04b605e908c823b067c90e411981d206b2089c0e9032101b603682a6821b067c2844109817a053207fc5b3034103de0a78351103d03ce2da867881e3081c7ee40ed8a1204b42758d6481ab00dc06a83f30e7e057c10380899d923b4437086d90dbe3b5c76d90690111034650382451455032e543871f159503160868a04817301b4078404b940a012c4f440b394c20abc54b40a984ba075c0f740a189ae044201dc0cb21aa051c076803b064e139c06d811d0e86107c09b4039814a00e204ec13b021e3be41a88cae80df173c1ca4063991e286202ec64500ba0792020c111019e117a01dc041222e031201cc1f5000217e40c140018002)) (q (ReplayFast.packedGroup 6 0xfa48ae400d80e600442738001002614e439c83cf163e0032009c41f0c96074c0504011879e2c7c008800d800a000454680190d2a014c1e780070232040c177800c802300041e7801100a6139c0cf877f0eae1f4409980c7078e083435683230d021a8c23b86c7013e004c0008019040e0362009c07302620004003801906560c7c14c8167054a0e144608ac104b6287a008c00103a619c4050400d840e3e92002c00100320014070800b801a2b22002c0010016006409580e1000a00dc1d380010032280c2cc82df002629ea005c0010032038450f800b200620ac8098010802704640068ac90002006408381231406132c00f400580260e9c00282af002a00343918001027e0f4400c886100ee0d4c0e082cb03ce0514415882f043a1e6c3bb874b0cbe18ca009c005055e004a00ac00100420062002c001027e1c8c1d38019000a0f44010800d000a04fc39183a7002a0f4c415882f102621ac3cd886100ee02bc3bb90650e960b2c1a5865f0c31005600283a706a62184009c817105e400a002c001027e1c8c1d38019056e0ad400a801306a60e1c1c6838b10c2003440a881b1026214c43987c5116602bc0b4816b047a1d2c01480510dc201f43d3907d0f621ef48eb81170912001405640138e4600041d380190026156c2b085650ace11bc0e3886d10ea21ac80b881d116619e416d88610eee1d2c0df82cb0cbe003409e86328027005439183a700261b5c2834015856e000409f8723074e0064349868d0dba1d2c459881310d6218403b80af03820b2c32283e10695004e09f87231c06262c15b813f0e460e9c00a8861102a206c4098873116602bc11e81bf0026017407f85b31186147c0ba80910ac61e4200ac1bd000204fc391801906be0b2c1648015015e21b44359017089622cc33c87770e9606fc32f855d11521c1c006c4f50019005616482cb06be06f4000813f0e460064322834b0fd622ac00980150332197c02e856d0b6611344668871117619e481b87070eed005609286e28027000400c817f09820172006c0010032002c1ec8831109e00340228097033200bc0f18075082207d402c400d8002225c006800b07b220ac80990e5006e00642c8814700222a3439b87d10d5a01cc000901321ca00dc1d58019000e06e40fc401193322b02006c00d143d003e0038212801b04ac501861d00170adc51c400183ea086c052800b0022065c000800d1a06062401d400d8436000405281f50022012421080bf0016065c00983cf001a054c007873723be055c04e400f8016006c00780230d2e2a32007c0130016006c15a83d91056404c04683a713320074095807a801b01cc0fa821b00260f3c58f80bf014a002c00881970146000402484210222006c3ab81a70d1202643138ed904821b3c3e8800f0019004600081f5017e086c0058013079e01d4008841f0842005408080f50d1217cc18a847519be005c0d7801d074e008c39b815723bd008e009800b00360ad45468071150d0076009800b1dfe006c15a83d7105a1f2c00e8f210d4227f200ec00b0126006a00bc0130016006c15a8eff079e04ac05c807b225e06c41d59035105a405c3af816d1591005610d842123d500460fa821b00020294005845f002e336c077400d87be1da4037400180e6002c05f821b03ea0294006801108be00041e58c450029005e080823501e900560529115005a19aa000c21b014a07d4008845f001a00dc009800b017e006c15a83cf058200f400a8771002e00740fe800101a100760268079008603aa00bc21b014a07d4008845f017e004c005801b056a00dc1e782c1007a003400a8843002e01ac27b821b014a002c00983cf0582006c15a832d00bd005e009800b0436006c1e78037035e0574097806300f50056396801d02be0942008c00d03ea02fc10d80a50016004c1e780cf08aa140c3c7805b049a0b040ce400d843602940fa8013001602fc00d82b5079e01240a4803700720342005c073002e002c05f8011001a004c1e780230fa20054205806510023c9c3bc808123fe00fc0369001057d00560fa800b0029008e008800b03ea081c0db4017802207d400581ff00ca0056338802a8023002c33881f501ce002c042400d801619c40398013079e07d405f800b001a004401b801501ce463421484710292090c77983c70796026c5de81f5039a17b200ad05103a90046039810523161cc485481ff03d61cb4111400d801602fc0fa8013079e00343788671002e1ccc33982070e4e004400a8110802f002c3388ebf03a90036103800b017e07d433887710019005666081ae801b01cc081824300ad002e03980bf03ea004c1e780a50016003400a80170ee2140c62290b10e8213a40864017801607d405280bf00260f3c00b81ab021a143c112869f09d20a0439691c2802f003400581f5017e029400983cf002e1cb4011878f006209ea011c1f5017e005c39680a5001600340118013079e07f438780318a6a06ba00bc1f5014a00348e58040802b005400b40238bea18a43c7401780e60f1c05286870ef2100c13687350a0619cc31481aa802b2c7c0528757034e00540d7814901b6117c01e902f1b1a03b200ac0c30e260894004827b04021b1a006c073001602fc3ab8013079e139c681817d001a1cdc10680bd004606ba006c0730016029466f8d0309ce) (q (ReplayFast.packedGroup 5 0x14508817300022a5400480370b66006454e85970e9e11b4809842d1046138c0078005152e000400480370276006454e85970d2a2a54482814b096603341a880d30ec6232c46690e110aa13542c580a30066001c3898573148629b441c83e523ae05aa007c0010032165c0028a1102e616cc236874f1046137c2168a9713ea003611d810703ea0602004c0010032001454e800913ea08ec00281070232043c54b4009800200640028a9d0b2e1a540e28009152e07ec3ae88c511962334809886710aa00340a380070d4e004a003c177000a2a543ab812b142216ec87786c9000e29fa004c0010032001454e85970d2a2a5407484e7025628442dd800f05d6002405180b709aa03944288f3114fd0026002800100321c4c004808714b1003e002812b1422139c074800100322a742cb8695152a07145218631072e09f446588cd101e215445284d50b160bb405187130206060453686fb020e0b9480d80f914fe0c6c39e400d800200642cb8695008a06ca005c005025628440008019153a165c0058a6d001220dc52c848d1189002e0028177025628440058a970002006454e85970d2a1d5c3898123001a1f5c3ec9017102e14a43ae835106a61bec4308a7f06e60924149400d800a284408f8bd3205e2962005c0010032001454e85970d2a1d5c0fd810b0eca1d745368a7f118a40bc8098bd314b1001e8178008800b225c003800500020064005838d0cf2233c468879f106a00345438c7b13e604ac91d8a0e801b000400c8007001619e4467879f001a0ad400d8695054a009415782b70eae0f3c5198c7b001e27bc09581de801f40bc00489ea801b001c000801901e6002a003c1f5001a00dc00382a5048a0f3c44b82c5001e1bec002800100320f6441687cb202e19e406b8a1f0256280c2cc81850946041c1088a7a801f0a94000801907b212ec41690170cf228e2003c0010032001c11682b50d321a9c7c040078002003c0038011039603c400381cb0dba004e1038fde8023000400680110dae1b840098e55040e3f82009c2071fc23f943a392171fc50046000801b01ba001c1e78fa91ba60d341a7902f0151001e00891d90002081c00980071fbd004e1038001001a00dc32d84f500321a54349868d00260054415882d105e404c3e5879b21ca1d343a5871b000200644968a1f0aba04ac4548a031de21c1a00ac00100321a5423c8a38802700dc1e781bf0e4222fc41a83d9054a1b7c1278fe50ede1dfa008c207002200041e783e900e6191c2ff85f50026005403f8fa0802b01cc32385ff0bea1b4403f8fac802701cc32385ff0bea01fc7d540118002001c10c8207008e) (ReplayFast.packedGroup 3 0x1403080730002006400180b50012166400380050ece07c420e8c9d151a00dc10d81471582072423680ab064a020c3e48617043d00265018007800200143b380190d2a013c2cb81f1000e068c01a86b113f5001e00280010ece07c4027841d13e60ff43e5901700aa185c025400580020064002800715ae1a5405a83f107e607d45028b4d1afa028c0718a7d004e29a451d82ad1ed5001e0538005800a000400c8a9f152a11b454e874f0b2e002401b85b30016001c09589f502e202c44118a9709be0032005c0010032001454e88c50c6208ac00589f4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34857 : (runProg 6 (evenMask 217) (s34857,get4 s34857 0) p34857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,(R (R Z4763 u8 8) u72 72),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5821 u103 103) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1177,(R (R Z4839 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z7086,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3999 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5148,Z1353,Z1353⟩,⟨Z2161,Z6372,Z2161,Z2161⟩,⟨(R u60 Z2959 60),(R Z7513 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z688,Z4326,Z688,Z688⟩,⟨(R u93 Z1498 93),(R Z5385 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z6538 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z7668 u44 44),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z4783 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5980,Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z6815,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨Z1199,(R (R Z4859 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z1976 u98 98),Z6148,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7207,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z503,(R (R Z4025 u8 8) u72 72),Z503,Z503⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R Z2213 u44 44),Z6416,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z3007 60),Z7535,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4434,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5464,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R Z6574 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,(R (R Z7705 u28 28) u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R (R Z4801 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1831,Z6014,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6842 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R (R Z4881 u8 8) u72 72) u103 103) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2033 56),Z6210,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2831,Z7314,Z2831,Z2831⟩⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,⟨Z1411,(R Z5277 u103 103),Z1411,Z1411⟩,⟨Z2240,Z6462,Z2240,Z2240⟩,⟨(R Z3049 u124 124),(R Z7567 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4589 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5551 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z6610,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3433,(R Z7733 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1143,(R (R Z4819 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1866 u98 98),(R Z6060 u28 28),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6953,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z325 u8 8),Z3946,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1329 u28 28),(R Z5073 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2084 45),Z6272,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2859 56),(R Z7491 u98 98),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4246 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1481 29),(R Z5343 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2306 45),(R Z6498 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),(R Z7616 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4666 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),Z5671,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6656,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3489,(R Z7799 u44 44),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R Z4769 u8 8) u72 72),Z995,Z995⟩,⟨Z1734,Z5935,Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R Z6772 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z1181,(R (R Z4843 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1947,Z6114,Z1947,Z1947⟩,⟨Z2734,Z7090,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4007 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1357,(R Z5163 u126 126),Z1357,Z1357⟩,⟨(R Z2183 u98 98),Z6382,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2982,(R Z7517 u28 28),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z708 80),(R Z4338 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),(R (R Z5396 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6546 u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),(R Z5990 u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6826,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z265,Z3842,Z265,Z265⟩,⟨(R u56 Z1205 56),(R (R Z4863 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1986,Z6156,Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R Z7231 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4031 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,(R Z5233 u126 126),Z1394,Z1394⟩,⟨Z2220,Z6426,Z2220,Z2220⟩,⟨Z3015,Z7540,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z807 80),(R Z4462 u126 126),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5475,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6582,Z2382,Z2382⟩,⟨Z3353,(R (R Z7712 u28 28) u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1127,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1127,Z1127⟩,⟨(R Z1844 u44 44),Z6022,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2603 113),(R Z6856 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),(R (R (R Z4887 u8 8) u72 72) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2042 56),Z6218,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7341,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z531,(R Z4160 u103 103),Z531,Z531⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5313 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,Z6470,Z2273,Z2273⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z7575,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4599,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5570 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6618,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,(R Z7742 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,(R (R Z4825 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1870 u98 98),Z6068,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6985 u28 28) u44 44),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,(R (R Z5080 u84 84) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6288,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7495,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4260 u84 84),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R (R Z6506 u28 28) u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R Z7635 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z957,(R (R Z4751 u8 8) u72 72),Z957,Z957⟩,⟨(R u128 Z1645 128),(R Z5723 u126 126),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6664,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3498,Z7804,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4773 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6799 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,(R (R Z4849 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1964,(R Z6126 u28 28),Z1964,Z1964⟩,⟨Z2743,Z7112,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4014 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1375,(R Z5192 u126 126),Z1375,Z1375⟩,⟨(R Z2187 u98 98),Z6392,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7523 u98 98),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z715,(R Z4362 u126 126),Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5411 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z6554 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R (R Z7688 u28 28) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1107,Z1107⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z6832 u28 28) u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3856,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1212,(R (R Z4869 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1994,(R Z6190 u28 28),Z1994,Z1994⟩,⟨(R u56 Z2795 56),(R Z7275 u44 44),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z512,(R (R (R Z4043 u8 8) u72 72) u126 126),Z512,Z512⟩,⟨Z1401,Z5249,Z1401,Z1401⟩,⟨Z2225,Z6434,Z2225,Z2225⟩,⟨Z3038,Z7544,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4519,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5524 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6590,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,(R (R Z7716 u28 28) u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R (R (R Z4811 u8 8) u72 72) u126 126),Z1133,Z1133⟩,⟨Z1852,Z6036,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6876,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6242,Z2067,Z2067⟩,⟨(R u56 Z2843 56),Z7375,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z554,(R Z4184 u126 126),Z554,Z554⟩,⟨(R u29 Z1468 29),(R Z5327 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6478,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7582 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z907,Z4619,Z907,Z907⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5615 u126 126),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6630 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3456,(R Z7761 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z4829 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u45 Z1886 45),(R Z6076 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7017 u44 44),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z6356,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7503,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4280 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5375 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6514 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3244 128),(R Z7640 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z979,(R (R Z4755 u8 8) u72 72),Z979,Z979⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5774,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2503 49),Z6676,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3505,(R Z7819 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z4777 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u49 Z2526 49),(R Z6807 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1195,(R (R Z4853 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z1972 u98 98),Z6138,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2750 56),Z7202,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z491,(R (R (R Z4020 u8 8) u72 72) u103 103),Z491,Z491⟩,⟨(R Z1384 u28 28),(R (R Z5206 u84 84) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2204,(R Z6406 u28 28),Z2204,Z2204⟩,⟨(R u60 Z3000 60),Z7531,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4392 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z5424,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R Z6562 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,(R (R Z7692 u28 28) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z1113,Z1113⟩,⟨Z1824,Z6006,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z6836 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨(R Z1222 u8 8),(R (R Z4875 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1999,Z6200,Z1999,Z1999⟩,⟨Z2803,(R Z7309 u28 28),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4048 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1407,Z5270,Z1407,Z1407⟩,⟨Z2236,(R Z6454 u98 98),Z2236,Z2236⟩,⟨Z3045,(R Z7550 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4546 u126 126),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5542,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2396 45),(R Z6602 u44 44),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3384,(R Z7721 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1137,(R (R Z4815 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1862,Z6050,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6948 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3883,Z320,Z320⟩,⟨Z1304,(R Z5057 u84 84),Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6258,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2850 56),Z7390,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z558,Z4196,Z558,Z558⟩,⟨(R u29 Z1474 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6486,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7589 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z929,(R Z4628 u103 103),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5623 u126 126),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2467 128),(R Z6638 u44 44),(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3463,(R Z7779 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3735,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1169,(R (R Z4833 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2705,Z7082,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3994 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1347,(R Z5113 u126 126),Z1347,Z1347⟩,⟨Z2154,Z6366,Z2154,Z2154⟩,⟨Z2942,Z7508,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5381 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R Z6524 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z7661,Z3263,Z3263⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4759 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5794 u103 103) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7833,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R (R (R Z4766 u8 8) u72 72) u126 126),Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5862 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6694,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3758,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1178,(R (R Z4840 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1940,Z6094,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z7087,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4003 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R Z5155 u126 126),Z1354,Z1354⟩,⟨Z2165,(R Z6374 u44 44),Z2165,Z2165⟩,⟨(R u60 Z2962 60),(R Z7514 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z689,Z4327,Z689,Z689⟩,⟨(R u93 Z1499 93),(R (R Z5388 u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z6540 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R Z7671 u44 44),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1801,Z5982,Z1801,Z1801⟩,⟨(R u49 Z2531 49),(R Z6818 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨Z1200,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1200,Z1200⟩,⟨Z1981,Z6150,Z1981,Z1981⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7208 u44 44),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z504,(R (R Z4026 u8 8) u72 72),Z504,Z504⟩,⟨Z1391,Z5225,Z1391,Z1391⟩,⟨(R Z2214 u44 44),Z6418,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3009 60),Z7536,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4436,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5465 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),(R Z6576 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3341,(R Z7706 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,(R (R Z4802 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1834,Z6016,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6848,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z4882 u8 8) u72 72) u103 103),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2035,Z6212,Z2035,Z2035⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7325 u44 44),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,⟨Z1412,Z5279,Z1412,Z1412⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨(R Z3050 u124 124),Z7570,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5557 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6612,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,(R (R Z7734 u44 44) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1144,(R (R Z4820 u8 8) u72 72),Z1144,Z1144⟩,⟨(R Z1867 u98 98),(R Z6062 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6955,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z340,(R (R Z3978 u8 8) u72 72),Z340,Z340⟩,⟨(R Z1330 u28 28),(R Z5074 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2096 45),Z6274,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7492,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4250,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5345 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2307 45),(R Z6500 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3182 u64 64),Z7625,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,(R Z4668 u126 126),Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5672 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 Z2478 128),Z6658,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3491,(R Z7800 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R (R Z4770 u8 8) u72 72),Z996,Z996⟩,⟨Z1735,Z5939,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6794,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1183,(R (R Z4844 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1948,Z6116,Z1948,Z1948⟩,⟨(R u56 Z2736 56),Z7091,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z466,(R (R Z4009 u8 8) u72 72),Z466,Z466⟩,⟨Z1358,(R (R Z5170 u103 103) u126 126),Z1358,Z1358⟩,⟨(R Z2184 u98 98),Z6384,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2992,(R Z7518 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z709 80),(R Z4340 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),(R (R Z5401 u84 84) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R Z6548 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z7678,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1091,Z1091⟩,⟨(R Z1814 u103 103),(R Z5992 u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6829 u28 28) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3843,Z267,Z267⟩,⟨Z1206,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1206,Z1206⟩,⟨Z1987,Z6162,Z1987,Z1987⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7240 u28 28),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4032 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨Z2221,Z6428,Z2221,Z2221⟩,⟨Z3018,Z7541,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z813 80),Z4474,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),(R Z5479 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,(R (R Z7713 u28 28) u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z4806 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1849,Z6024,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3876,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1267 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 Z2044 56),Z6220,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7345 u28 28),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z538,Z4162,Z538,Z538⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5317 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2279,Z6472,Z2279,Z2279⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R Z7578 u28 28) u98 98),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,Z4600,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5608,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6620,Z2435,Z2435⟩,⟨Z3452,(R Z7745 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z4826 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6987 u28 28),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3983 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,(R (R Z5086 u84 84) u126 126),Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7497,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4265 u84 84),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5362 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z6508 u28 28) u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R (R Z7636 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,(R (R (R Z4752 u8 8) u72 72) u84 84),Z959,Z959⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5759 u126 126),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2490 49),Z6666,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z7808,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4774 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨Z2522,Z6800,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R (R Z4850 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1965,(R Z6130 u98 98),Z1965,Z1965⟩,⟨(R u56 Z2746 56),Z7114,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z477,(R (R Z4015 u8 8) u72 72),Z477,Z477⟩,⟨Z1380,(R Z5193 u84 84),Z1380,Z1380⟩,⟨(R Z2188 u98 98),Z6394,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2996 u124 124),(R (R Z7524 u44 44) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z722,(R Z4364 u126 126),Z722,Z722⟩,⟨(R u29 Z1507 29),(R (R Z5417 u84 84) u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z6556 u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R (R Z7689 u28 28) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1108,Z1108⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨Z2575,(R Z6833 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z272,Z3858,Z272,Z272⟩,⟨(R u56 Z1214 56),(R (R Z4870 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1995,(R Z6192 u28 28),Z1995,Z1995⟩,⟨(R u56 Z2796 56),Z7285,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1402,Z5251,Z1402,Z1402⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨Z3042,(R Z7546 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4520,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2393 45),Z6592,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3375,(R Z7718 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,(R (R Z4812 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1853,Z6038,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6887,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,⟨(R u93 Z1292 93),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6246,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2844 56),(R Z7380 u44 44),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z555,Z4186,Z555,Z555⟩,⟨(R u29 Z1469 29),(R Z5328 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z6480,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7583 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5617 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6632 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,(R Z7769 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,⟨Z1160,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6078,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7029,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z406,(R (R Z3990 u8 8) u72 72),Z406,Z406⟩,⟨Z1344,Z5105,Z1344,Z1344⟩,⟨Z2133,(R Z6358 u28 28),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z7504,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4284 u84 84) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5376 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z6516 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3245 128),(R Z7641 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z980,(R (R Z4756 u8 8) u72 72),Z980,Z980⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5782,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2505 49),Z6678,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z7821 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6810,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3803,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,(R (R Z4854 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1973 u98 98),Z6140,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2754,Z7203,Z2754,Z2754⟩⟩,⟨⟨Z492,(R (R Z4022 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1385 u28 28),Z5210,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2209,(R Z6410 u98 98),Z2209,Z2209⟩,⟨(R u60 Z3002 60),(R Z7532 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4422,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z6564 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,(R (R Z7694 u28 28) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1114,Z1114⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z6839 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1229,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1229,Z1229⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨Z2804,Z7311,Z2804,Z2804⟩⟩,⟨⟨(R u12 Z519 12),Z4122,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1408,Z5272,Z1408,Z1408⟩,⟨Z2237,(R Z6456 u98 98),Z2237,Z2237⟩,⟨(R Z3046 u124 124),Z7552,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4551,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5543 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R Z6604 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,(R Z7723 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,(R (R Z4816 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1863,Z6054,Z1863,Z1863⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6262,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2852 56),Z7393,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z559 u76 76),Z4202,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5333 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6488,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7598 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4642 u103 103) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5653,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2469 128),(R Z6644 u44 44),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3737,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1170,(R (R (R Z4836 u8 8) u72 72) u126 126),Z1170,Z1170⟩,⟨Z1931,Z6086,Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z7083,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3995 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5118,Z1348,Z1348⟩,⟨Z2156,Z6367,Z2156,Z2156⟩,⟨Z2946,Z7509,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6526 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3300 128),Z7662,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5795 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6683,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,(R (R Z4767 u8 8) u72 72),Z992,Z992⟩,⟨Z1723,Z5879,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3759,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1179,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1179,Z1179⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7088 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R (R Z4005 u8 8) u72 72),Z455,Z455⟩,⟨Z1355,Z5156,Z1355,Z1355⟩,⟨Z2174,Z6378,Z2174,Z2174⟩,⟨Z2965,(R (R Z7515 u28 28) u44 44),Z2965,Z2965⟩⟩,⟨⟨(R Z694 u16 16),Z4334,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z5389 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z6542 u44 44) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7673,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R u93 Z1077 93),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5984,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R Z6822 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3829,Z255,Z255⟩,⟨Z1201,(R (R Z4861 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1983,Z6152,Z1983,Z1983⟩,⟨(R Z2783 u120 120),Z7209,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z505,(R (R Z4027 u8 8) u72 72),Z505,Z505⟩,⟨Z1392,(R Z5227 u103 103),Z1392,Z1392⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨Z3011,Z7537,Z3011,Z3011⟩⟩,⟨⟨Z776,Z4442,Z776,Z776⟩,⟨(R u93 Z1534 93),(R Z5473 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6578,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z7707 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z4803 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1837,Z6018,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6849 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4883 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2036 56),Z6214,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2835 u120 120),(R Z7332 u28 28),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,⟨Z1440,(R Z5283 u126 126),Z1440,Z1440⟩,⟨Z2269,(R Z6466 u44 44),Z2269,Z2269⟩,⟨Z3051,(R Z7571 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4593,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5559 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6614,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3437,(R Z7735 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1145,(R (R Z4821 u8 8) u72 72),Z1145,Z1145⟩,⟨(R Z1868 u98 98),(R Z6064 u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2647 56),(R (R Z6982 u28 28) u98 98),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z343,(R (R Z3979 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1333 u28 28),(R Z5078 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2107,Z6278,Z2107,Z2107⟩,⟨(R (R u56 Z2862 56) u64 64),Z7493,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z564,(R Z4254 u84 84),Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),(R Z6502 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3183,(R (R Z7633 u28 28) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z941,(R Z4686 u126 126),Z941,Z941⟩,⟨Z1643,(R Z5707 u126 126),Z1643,Z1643⟩,⟨(R u80 Z2479 80),Z6660,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3495,(R Z7801 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4771 u8 8) u72 72),Z999,Z999⟩,⟨Z1736,Z5947,Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R Z6795 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1184,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1184,Z1184⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨(R u56 Z2737 56),Z7093,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4011 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1359,(R Z5171 u103 103),Z1359,Z1359⟩,⟨Z2185,Z6386,Z2185,Z2185⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7519 u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z711 80),Z4342,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),(R Z5403 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R Z6550 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z7680,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1095,Z1095⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z6830 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3847,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 Z1208 56),(R (R Z4867 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1989,Z6182,Z1989,Z1989⟩,⟨Z2787,(R (R Z7241 u28 28) u44 44),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4041 u8 8) u72 72) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1396,Z5238,Z1396,Z1396⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨Z3025,Z7542,Z3025,Z3025⟩⟩,⟨⟨(R u80 Z819 80),(R Z4506 u126 126),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1557 29),(R Z5492 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2384 45),Z6586,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3359,(R (R Z7714 u28 28) u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,(R (R Z4807 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6863 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3877,Z298,Z298⟩,⟨(R u93 Z1281 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),Z6224,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2839 u103 103),(R (R Z7346 u28 28) u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5318 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6474,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z7580 u28 28),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z894,Z4604,Z894,Z894⟩,⟨(R u93 Z1595 93),Z5610,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6622,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3454,(R (R Z7748 u44 44) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z4827 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u45 Z1873 45),Z6072,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6994 u44 44) u98 98),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3984 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,Z5093,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z7498,Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4276 u84 84),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5373 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6510 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z7637 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4753 u8 8) u72 72),Z960,Z960⟩,⟨(R u80 Z1649 80),(R (R Z5766 u103 103) u126 126),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2497 49),Z6668,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3501,Z7810,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z4775 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z1966,Z6134,Z1966,Z1966⟩,⟨(R u56 Z2748 56),(R Z7152 u44 44),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z478,(R (R Z4016 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1381 u28 28),(R Z5198 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7525 u98 98),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u29 Z1508 29),Z5419,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R Z6558 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3327,(R (R (R Z7690 u28 28) u44 44) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1111,Z1111⟩,⟨Z1821,(R Z6002 u44 44),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6834 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3859,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u56 Z1216 56),(R (R Z4871 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1996,(R Z6194 u98 98),Z1996,Z1996⟩,⟨(R u56 Z2797 56),Z7307,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4046 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨Z2232,Z6442,Z2232,Z2232⟩,⟨Z3043,(R Z7547 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4527,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1567 29),(R Z5530 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z6594,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3378,(R Z7719 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,(R (R Z4813 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,Z3881,Z316,Z316⟩,⟨(R u93 Z1293 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6250 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u56 Z2846 56),(R Z7381 u44 44),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z556,Z4187,Z556,Z556⟩,⟨(R u29 Z1472 29),(R Z5330 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z6482,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7584 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5618,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6634 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3460,Z7770,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨Z1165,(R (R Z4831 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z6080,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z7039,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3991 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5107 u103 103),Z1345,Z1345⟩,⟨Z2136,(R Z6362 u98 98),Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z7505 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4296 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5377 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z6518 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3246 128),(R Z7653 u44 44),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z981,(R (R Z4757 u8 8) u72 72),Z981,Z981⟩,⟨Z1659,(R Z5788 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R Z7825 u44 44),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1791,Z5974,Z1791,Z1791⟩,⟨(R u49 Z2528 49),(R Z6811 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3806,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1197,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1197,Z1197⟩,⟨Z1974,(R Z6142 u44 44),Z1974,Z1974⟩,⟨Z2770,(R Z7204 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z495,(R (R Z4023 u8 8) u72 72),Z495,Z495⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨(R Z2211 u44 44),(R Z6412 u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3005 60),Z7533,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4426,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5436,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6570,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R Z7697 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R (R Z4799 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1828,Z6010,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z6840 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4877 u8 8) u72 72) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,Z6204,Z2030,Z2030⟩,⟨Z2807,Z7312,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z521 12),Z4132,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1409,(R Z5275 u126 126),Z1409,Z1409⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨(R Z3047 u124 124),Z7555,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5546,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z6606,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3413,(R Z7724 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R (R Z4817 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1864,Z6056,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6951,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3886,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1315,Z5061,Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6266 u44 44),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 Z2853 56),Z7489,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4206,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5339 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),(R (R Z6494 u28 28) u98 98),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3179 u64 64),Z7606,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4647 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,Z5666,Z1637,Z1637⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6648 u44 44),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3465,(R Z7797 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3738,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1172,(R (R Z4837 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1934,Z6088,Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z7084 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3996 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z5125 u126 126),Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z6368,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2947 60),Z7510,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5383 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6534 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7663,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4761 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5800 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6684,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R (R Z4768 u8 8) u72 72) u84 84),Z993,Z993⟩,⟨Z1733,Z5899,Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R Z6768 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3760,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1180,(R (R Z4842 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1945,Z6106,Z1945,Z1945⟩,⟨Z2731,Z7089,Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4006 u8 8) u72 72),Z459,Z459⟩,⟨Z1356,Z5158,Z1356,Z1356⟩,⟨Z2178,Z6380,Z2178,Z2178⟩,⟨Z2971,(R Z7516 u28 28),Z2971,Z2971⟩⟩,⟨⟨(R Z695 u16 16),Z4336,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z6544 u44 44) u98 98),Z2329,Z2329⟩,⟨(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z7674,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),(R Z5986 u28 28),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6823,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨Z1203,(R (R Z4862 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1984,Z6154,Z1984,Z1984⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7227 u28 28),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4030 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1393,Z5228,Z1393,Z1393⟩,⟨Z2219,(R Z6422 u44 44),Z2219,Z2219⟩,⟨Z3012,(R Z7539 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z806 80),Z4446,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),Z5474,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,(R Z7708 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3645,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1125,(R (R Z4804 u8 8) u72 72),Z1125,Z1125⟩,⟨(R Z1839 u44 44),Z6020,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2602 113),Z6850,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,(R (R Z4884 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u56 Z2038 56),Z6216,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7336 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z530,(R Z4159 u103 103),Z530,Z530⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5286 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2270,(R Z6468 u44 44),Z2270,Z2270⟩,⟨(R u60 Z3054 60),Z7572,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4596,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5560 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6616,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3439,(R (R Z7741 u44 44) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1146,Z1146⟩,⟨Z1869,Z6066,Z1869,Z1869⟩,⟨(R u60 Z2648 60),(R Z6984 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3980 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,(R Z5079 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7494 u44 44),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4257 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),(R Z5353 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),(R Z6504 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3211,(R Z7634 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z954,(R Z4730 u126 126),Z954,Z954⟩,⟨(R u80 Z1644 80),Z5719,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6662,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3496,Z7803,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R (R Z4772 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1737,Z5954,Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6798,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1186,(R (R Z4848 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1960,Z6122,Z1960,Z1960⟩,⟨Z2742,(R Z7107 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4012 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,(R Z5176 u126 126),Z1360,Z1360⟩,⟨(R Z2186 u98 98),Z6390,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7522 u98 98),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z712 80),Z4346,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z5407 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z6552 u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7682,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1101,Z1101⟩,⟨(R Z1817 u103 103),Z5996,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6831 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3854,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u56 Z1210 56),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1990,Z6186,Z1990,Z1990⟩,⟨(R u56 Z2791 56),(R Z7245 u28 28),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4042 u8 8) u72 72) u126 126),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1400,Z5248,Z1400,Z1400⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,⟨Z3037,Z7543,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4510,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5512,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z6588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,(R (R Z7715 u28 28) u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,(R (R Z4808 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1851,Z6034,Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R Z6867 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z4892 u8 8) u72 72) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u8 8),Z6238,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u56 Z2841 56),(R Z7347 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5319 u84 84) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6476,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7581 u28 28) u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z906,(R Z4616 u126 126),Z906,Z906⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u44 44),Z6624,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3455,(R (R Z7749 u44 44) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z4828 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u45 Z1879 45),(R Z6074 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7009 u44 44),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,(R Z5100 u126 126),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6354,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7501 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,(R Z4277 u84 84),Z618,Z618⟩,⟨(R u93 Z1489 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6512 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3242 128),(R Z7639 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z962,(R (R Z4754 u8 8) u72 72),Z962,Z962⟩,⟨(R u128 Z1650 128),Z5773,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2498 49),Z6674,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3503,(R Z7818 u44 44),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1015 u28 28),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1783,Z5964,Z1783,Z1783⟩,⟨(R u49 Z2525 49),Z6806,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z4852 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1971 u98 98),Z6136,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2749 56),Z7165,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z484,(R (R (R Z4019 u8 8) u72 72) u103 103),Z484,Z484⟩,⟨(R Z1383 u28 28),(R (R Z5200 u84 84) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,Z6404,Z2203,Z2203⟩,⟨Z2999,(R Z7527 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),(R Z4391 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5423 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z6560 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R (R Z7691 u28 28) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1112,Z1112⟩,⟨Z1822,(R Z6004 u44 44),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z6835 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨(R u56 Z1219 56),(R (R (R Z4874 u8 8) u72 72) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1998,Z6198,Z1998,Z1998⟩,⟨Z2801,Z7308,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4047 u8 8) u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1406,(R Z5269 u103 103),Z1406,Z1406⟩,⟨Z2235,(R Z6450 u28 28),Z2235,Z2235⟩,⟨Z3044,(R Z7548 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4531,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z6596,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3382,(R Z7720 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,(R (R Z4814 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1861,Z6048,Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6947,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z3882,Z318,Z318⟩,⟨(R u93 Z1299 93),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6254 u98 98),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2847 56),Z7386,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z557,Z4194,Z557,Z557⟩,⟨(R u29 Z1473 29),(R Z5331 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6484,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7585 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,(R Z4625 u103 103),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5619,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6636 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3462,(R Z7776 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3733,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1167,(R (R Z4832 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z6082,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z7054,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3992 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1346,Z5108,Z1346,Z1346⟩,⟨Z2145,Z6365,Z2145,Z2145⟩,⟨(R u113 Z2939 113),Z7506,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4308 u84 84) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5380 u84 84) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6520 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3254,(R Z7660 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z982,(R (R Z4758 u8 8) u72 72),Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5790 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6681,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R Z7830 u44 44),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1065,Z1065⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1198,(R (R Z4858 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z1975 u98 98),Z6146,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2779,Z7206,Z2779,Z2779⟩⟩,⟨⟨Z502,(R (R Z4024 u8 8) u72 72),Z502,Z502⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3006 60),Z7534,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4427,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R Z5441 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R (R Z7698 u28 28) u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,(R (R Z4800 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z6841 u44 44) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2032,(R Z6206 u44 44),Z2032,Z2032⟩,⟨Z2828,(R Z7313 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z522 12),Z4138,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1410,Z5276,Z1410,Z1410⟩,⟨Z2239,Z6460,Z2239,Z2239⟩,⟨(R Z3048 u124 124),Z7559,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5550,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6608,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z7725 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1142,Z1142⟩,⟨(R Z1865 u98 98),(R Z6058 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6952 u44 44),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z323 u8 8),Z3938,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1327,Z5066,Z1327,Z1327⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u56 Z2856 56),(R Z7490 u28 28),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4224 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5342 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R (R Z6496 u28 28) u98 98),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3180 u64 64),(R Z7612 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4656,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1639 128),Z5667,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2473 128),Z6654,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3488,(R Z7798 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3739,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1175,(R (R Z4838 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1936,Z6090,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z7085 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3998 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5128,Z1350,Z1350⟩,⟨(R Z2159 u44 44),Z6370,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2958 60),(R (R Z7512 u28 28) u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z5384 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6536 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R Z7667 u44 44),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4762 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5805 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6690,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,Z7846,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34857 ok34857)
