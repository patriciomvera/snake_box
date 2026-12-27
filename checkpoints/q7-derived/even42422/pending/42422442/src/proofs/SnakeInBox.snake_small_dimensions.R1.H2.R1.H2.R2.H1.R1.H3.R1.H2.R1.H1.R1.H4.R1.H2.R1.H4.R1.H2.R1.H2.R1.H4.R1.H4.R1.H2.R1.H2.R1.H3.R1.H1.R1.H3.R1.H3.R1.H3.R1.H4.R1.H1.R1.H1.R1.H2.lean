import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s44655 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1974497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 963869282075697204) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 125908377215173) (lf 918828887218683948) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 792724803277864972) (lf 15101272273) (lf 15101272273))) (node (node (lf 110512261111943) (lf 3506479) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 138546787237955) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996939) (lf 7896026217641687826484) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 114361021677590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785684) (lf 9297969747952281223198) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8929188018558074372242) (lf 900825483825446976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127393965) (lf 14497022128) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 999903581552427150) (lf 900827138461597726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516147) (lf 8855247895680004816936) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 1135030259721961550) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852679253) (lf 1108015264664830060) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 1080963977066709046) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8855446056262632734764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 7305586271203111387150) (lf 1892515) (lf 1892515))) (node (node (lf 909820592747806859) (lf 3522875) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524477583) (lf 1135030259721961507) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 918833285265195060) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461640) (lf 101166882258980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283269) (lf 3244397) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 8855301933377975222302) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470319253) (lf 1135012667535769664) (lf 134704470319253) (lf 134704470319253)) (node (lf 13503521126143666995246) (lf 135253890302070) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29140078338053) (lf 1134996726899245086) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 9298059825442386935848) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 96766955577364) (lf 1827037) (lf 1827037)) (lf 1135041812513980628))) (node (node (node (lf 11074183301) (lf 3277079) (lf 11074183301) (lf 11074183301)) (node (lf 7181033515) (lf 963875879145439267) (lf 7181033515) (lf 7181033515)) (node (lf 1477220814650114056) (lf 864786791201767470) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 6778560549) (lf 118759604994062) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 9297915704756752678942) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 7379562420672666271798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 1044949473765949476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985488007) (lf 3277175) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 963857187447881758) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1080973869248528456) (lf 1761367) (lf 1761367)) (node (lf 202317723697256) (lf 14497218744) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 8412526037914533249156) (lf 1008900880973791267) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564831) (lf 7527055302971760164908) (lf 1564831) (lf 1564831)) (node (lf 1843421) (lf 792723703497785352) (lf 1843421) (lf 1843421)) (lf 16577781975))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 1008916274136809539) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 963865983540903982) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 114361021661204) (lf 7047274535) (lf 7047274535))) (node (node (lf 95668115988618) (lf 3375445) (lf 95668115988618) (lf 95668115988618)) (node (lf 3691405331) (lf 7379481342685233922078) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898653896) (lf 9298077847537477845046) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110016824881924623630630988) (lf 118759605190694) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 6715389554328785485864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 8855392030659290234956) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145169) (lf 118761216049220) (lf 16175145169) (lf 16175145169))) (node (node (lf 127004935774343) (lf 107214061289518) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 819749695416352812) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 118759604944904) (lf 15101321375) (lf 15101321375)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335429) (lf 16980517057) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 1008913530995081268) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 9298077842039919706156) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 118759068106764) (lf 876645) (lf 876645))) (node (node (lf 900812293645844612) (lf 3424565) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810471) (lf 1008922877850550356) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 7379562419573154644020) (lf 13758980235) (lf 13758980235)) (node (lf 7584161893) (lf 114361558548502) (lf 7584161893) (lf 7584161893))) (node (node (lf 3556941843) (lf 3539297) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740181) (lf 819741998834958366) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 8855337980866691924032) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368015970476) (lf 134152768061556) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1843393) (lf 107212987547678) (lf 1843393) (lf 1843393)) (node (lf 417835) (lf 7896026211044618059816) (lf 417835) (lf 417835)) (node (lf 123159866671304) (lf 8855446078252865290324) (lf 123159866671304) (lf 123159866671304)) (node (lf 8389566517) (lf 1108015265201700972) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630585349) (lf 3522827) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 900825483422752832) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023044231) (lf 810743595673223214) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 936838891976294414) (lf 1990851) (lf 1990851))) (node (node (lf 3020005381) (lf 3440961) (lf 3020005381) (lf 3020005381)) (node (lf 96218744414351) (lf 1135039058432458864) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 9298077846437966217268) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110232232) (lf 118759068303396) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3691175955) (lf 3244399) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 7822320294045380313118) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 9298113881832055013440) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 134154915545204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99517413531813) (lf 864783491928686632) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 1134999473396236328) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 12349472891) (lf 1827019) (lf 1827019)) (lf 1135041811574325428))) (node (node (node (lf 1006706695) (lf 3473689) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 8855301942174068244526) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 118761215606798) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497671) (lf 3424585) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607919) (lf 7084324430306089467934) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028197556295) (lf 7896071254737473241142) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 1107999868549251108) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 819742003734659206) (lf 3424633) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672326) (lf 8265105225299742343240) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107185) (lf 134154378739828) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30239724199943) (lf 1080971124496269356) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 8855220876281263800364) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 828753600028393480) (lf 16980353229) (lf 16980353229)) (lf 1112522164304265398))) (node (node (node (lf 13355835527) (lf 3260711) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292621) (lf 1008918473160097859) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013001) (lf 8265096203806836424750) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 118759605043220) (lf 7986798631) (lf 7986798631))) (node (node (lf 149534520999944) (lf 3539285) (lf 149534520999944) (lf 149534520999944)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430984) (lf 1080963973643878454) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057873069) (lf 936857585284857894) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14765162636) (lf 756691603313459230) (lf 14765162636) (lf 14765162636)) (node (lf 106115288719529) (lf 8264916056523206393896) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164759) (lf 9298122895628379537484) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1108004268743245892) (lf 1990771) (lf 1990771))) (node (node (lf 127005875298439) (lf 1008901984982138926) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 9297978762848117375020) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 972885280778911752) (lf 1843297) (lf 1843297)) (lf 16980484317)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 864791188510081078) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 1080958476085739564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1071957875780075532) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 1008923977362178134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 7896071253637961613364) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 1098979474215436310) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704687637) (lf 3309923) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 8855256897381701435422) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 7896125303430559924288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856929871) (lf 118760410579012) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352291) (lf 963857187447791646) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 9298167937122211463254) (lf 761883) (lf 761883)) (lf 68727329169461))) (node (node (node (lf 4630814725) (lf 3408145) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 918841539252813888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466154191170060422) (lf 9297969756748374245422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 101166882078734) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3547567) (lf 11610988683) (lf 11610988683)) (node (lf 131404458745999) (lf 6641584558137745408030) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960662733) (lf 1080962874132250676) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 1107982276363206692) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838659591) (lf 3375473) (lf 5838659591) (lf 5838659591)) (node (lf 11437512784544503578662) (lf 9298059819944828796958) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 8855446067257749012544) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943791) (lf 891820490707484740) (lf 16040943791) (lf 16040943791))) (node (node (lf 125906229469349) (lf 1134999476013858856) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 8855401018067335692328) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 13960151163) (lf 6510321749) (lf 6510321749)) (lf 7986798679))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 1135012667535654947) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 8855337970971087274030) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1098992667818098702) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301854223) (lf 3490125) (lf 5301854223) (lf 5301854223)) (node (lf 864788446912544936) (lf 7822194193255813709854) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12322920480632667160590) (lf 900819986267308086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722662957) (lf 1098997067341004836) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 963870386419851398) (lf 3539321) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248573974) (lf 9298239987019668127816) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16175194289) (lf 130856380727406) (lf 16175194289) (lf 16175194289))) (node (node (lf 88859811084653856798556166) (lf 878301994572759086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 7527082324569524437036) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 114361021562888) (lf 6510338135) (lf 6510338135)) (lf 25233899624))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 8855401021365870575662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 1098992668220751892) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7084360459103108497438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 8855392018564662329398) (lf 5839151123) (lf 5839151123)) (node (lf 132507057823949) (lf 1044949473900167206) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960965571011592206) (lf 878297595452440606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717040857256) (lf 783718699374067752) (lf 101717040857256) (lf 101717040857256)) (node (lf 8191327264458147414166) (lf 963886874261880910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 1044953874094161990) (lf 16443662547) (lf 16443662547))) (node (node (lf 8486322021408760414342) (lf 1135002771931029550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 7822284272944942678060) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818524) (lf 1044949471886901256) (lf 193520556818524) (lf 193520556818524)) (lf 2023615)))) (node (node (node (node (lf 1597579) (lf 3326211) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 1008906378532012067) (lf 101716705222821) (lf 101716705222821)) (node (lf 47834058006599) (lf 9298113870836938735660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 1098997065730392076) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3522871) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 1080987063388209187) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124496039062568972) (lf 900818886755680308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388489) (lf 9076861016248450646038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283283) (lf 3228009) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 864777995108745246) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 954868679756595264) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856700463) (lf 127557308907624) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1400995) (lf 1080953531370700830) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 114358336315400) (lf 778267) (lf 778267)) (lf 139104664461525))) (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 107215269249088) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8855256906177794457646) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1062946278613024782) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472325) (lf 3260741) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651726) (lf 7822176178857304195102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 8855401024664405458996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1098979475154960420) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8265060166213724373022) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 8265060189303468556360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 1098986073566904388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125906229436549) (lf 918841537910636588) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 9298239969427482083368) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1108015258960576620) (lf 8389369941) (lf 8389369941)) (lf 13798700558169410289718))) (node (node (node (lf 4764917767) (lf 3522847) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 918844288233209928) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 8265060175009817395246) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 792723704303091732) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3440975) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 918834384776822838) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429645) (lf 114361021808678) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 18790662152) (lf 3391869) (lf 18790662152) (lf 18790662152)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1080976068271784012) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 1108013064030961768) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96218610196615) (lf 878307492130979886) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581241) (lf 8855247897879028072492) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 1107982274484158472) (lf 6376054815) (lf 6376054815)) (lf 2072701))) (node (node (node (lf 335881) (lf 3522861) (lf 335881) (lf 335881)) (node (lf 130303739076749) (lf 123156241842254) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 9298239972726016966702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 936838892513165334) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 7822230222052832739358) (lf 64325524299797) (lf 64325524299797)) (node (lf 14295916691) (lf 8855446061760190873654) (lf 14295916691) (lf 14295916691)) (node (lf 132507057627309) (lf 9076861025044543668262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12819095703) (lf 819741998096760862) (lf 12819095703) (lf 12819095703)) (node (lf 499763) (lf 7084360464600666636328) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1008923970718318670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 130856380924014) (lf 16309182643) (lf 16309182643))) (node (node (lf 57727112241189) (lf 864790088998453300) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 9298023798844391161900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 9076861008551869251592) (lf 1843423) (lf 1843423)) (lf 135255903944894))))) (node (node (node (node (node (lf 1106053) (lf 1974465) (lf 1106053) (lf 1106053)) (node (lf 1333122667058069512) (lf 1008905279020367907) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 117111478853765) (lf 7896125292435443646508) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843417) (lf 936839991353720844) (lf 1843417) (lf 1843417))) (node (node (lf 110512261111941) (lf 3522863) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062946280693858444) (lf 138551552344142) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181295691) (lf 8264961099116549947444) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 118759068188694) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 11363716796102272647188) (lf 7084369466302363254814) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167116) (lf 127555698294888) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1581215) (lf 918823944785068062) (lf 1581215) (lf 1581215)) (node (lf 516139) (lf 9297969753449839362088) (lf 516139) (lf 516139)) (node (lf 1008925627905638600) (lf 1135039055815114830) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7852679221) (lf 1062977069904658536) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 1135007169977434147) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 9298167914032467279916) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 936831195394785294) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 1135030262339436640) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 7896125296833490157620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461608) (lf 882802294994272292) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 954862087049461892) (lf 3342701) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 9298023791147809767454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510599237829) (lf 7896161332227578953792) (lf 121510599237829) (lf 121510599237829)) (node (lf 110620845065368920025317422) (lf 127557845778536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88255274378863047984037892) (lf 1134993975838007326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 8265060171711282511912) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 114359141621780) (lf 1810643) (lf 1810643)) (lf 1135041812513980596))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 963875879145463872) (lf 11745468587) (lf 11745468587)) (node (lf 1477237857281687560) (lf 7822284274044454305838) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906709733) (lf 1098979473678565390) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497675) (lf 3260743) (lf 2080497675) (lf 2080497675)) (node (lf 132503030849709) (lf 6420241643651337650206) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 7527136373262611120182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 1062963872275464228) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532423) (lf 3309943) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505339063) (lf 1008893184392675358) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003847) (lf 1135017065582280776) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107241) (lf 127557308973160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412526040113556504708) (lf 1008900885470511148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 828752500516749320) (lf 14832804045) (lf 14832804045)) (lf 16577781943))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 954875276826345539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 1008901980485697582) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 118759068172308) (lf 7449927751) (lf 7449927751))) (node (node (lf 95668115988614) (lf 3391829) (lf 95668115988614) (lf 95668115988614)) (node (lf 7717969971) (lf 7527055295275178770462) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 954863182198456374) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016382146554406048989228) (lf 1044936279760633894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220749) (lf 3539325) (lf 1220749) (lf 1220749)) (node (lf 9076653868811560468630) (lf 7084324435803647606824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 9298113888429124780108) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145137) (lf 1044949475913433156) (lf 16175145137) (lf 16175145137))) (node (node (lf 100617059360903) (lf 954858789453594670) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 7896026213243641315372) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 1044936277747367944) (lf 1827031) (lf 1827031)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1597573) (lf 138554573062336) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 1080962877555081268) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840311429) (lf 954857684640317484) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 1062946278478807052) (lf 827459) (lf 827459))) (node (node (lf 109962438189190) (lf 3473717) (lf 109962438189190) (lf 109962438189190)) (node (lf 61027123585063) (lf 1080980471888609364) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772246155) (lf 7527136372163099492404) (lf 15772246155) (lf 15772246155)) (node (lf 7584161865) (lf 118759605059606) (lf 7584161865) (lf 7584161865))) (node (node (lf 5704425491) (lf 3162467) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025331) (lf 7822239229252087496734) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 9298059838636526469184) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298226494919463764140) (lf 135252279689334) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15033958558) (lf 954852741804097566) (lf 15033958558) (lf 15033958558)) (node (lf 94905178124558540946620442) (lf 8264961092519480180776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 9298167936022699835476) (lf 778333) (lf 778333)) (node (lf 7852564565) (lf 9076861061328427384936) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 900827140743299136) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 7896017207143898185774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 792724803412082702) (lf 1990819) (lf 1990819))) (node (node (lf 5167489029) (lf 3473729) (lf 5167489029) (lf 5167489029)) (node (lf 131403384971431) (lf 1135039060579942512) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 954862082686828596) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992018976014504) (lf 1044931881579905060) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5838659603) (lf 3285391) (lf 5838659603) (lf 5838659603)) (node (lf 34638307581975) (lf 7896107270340352737310) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 8265105220901695832128) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194343) (lf 135254427172982) (lf 16175194343) (lf 16175194343))) (node (node (lf 95119098552453) (lf 878307491728326696) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 8265096200508301541416) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 14496956443) (lf 1728715) (lf 1728715)) (lf 2023543))) (node (node (node (lf 1543577607) (lf 3490073) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 1008913531800387648) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 9298023799943902789678) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1044949472289554446) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239495) (lf 3457353) (lf 3154239495) (lf 3154239495)) (node (lf 106114751766697) (lf 7379472335485979164702) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 59930564993069) (lf 1044953871812460580) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 963857191810515078) (lf 3449251) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100617327796375) (lf 8265096195010743402526) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 8855401035659521736776) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16175194345) (lf 135253890367606) (lf 16175194345) (lf 16175194345))) (node (node (lf 56628540203047) (lf 1135001675037114412) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 9297942734051098345516) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810637) (lf 936839991085285384) (lf 1810637) (lf 1810637)) (lf 7986913385))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 1008918479804039244) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 8855392014166615818286) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1098979474081218580) (lf 6912794663) (lf 6912794663))) (node (node (lf 18253725708) (lf 3359063) (lf 18253725708) (lf 18253725708)) (node (lf 12282388627) (lf 8855220868584682405918) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 1135007169977630774) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127639757) (lf 972886382303821862) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302559) (lf 774706001822973982) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 9297933724652820332584) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 8855446073854818779212) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 9076861041537218084932) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715398561535624495238) (lf 1008901980485607470) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 7379562415175108132908) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 936857583271591944) (lf 193520556818524) (lf 193520556818524)) (lf 139104597410012)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 100066497511478) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 1135001672419491884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1107986672799105036) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3408183) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11142328842320922066958) (lf 1135024764781297750) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 972885281718435862) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 9297978755151535980574) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 8265060184905422045248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856929839) (lf 114362498285638) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 417827) (lf 1008895937332641822) (lf 417827) (lf 417827)) (node (lf 12752142506) (lf 864783492666884136) (lf 12752142506) (lf 12752142506)) (node (lf 778323) (lf 9298239994716249522262) (lf 778323) (lf 778323)) (lf 139104664576213))) (node (node (node (lf 9463472261) (lf 3440913) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 105558351282211) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 7084369475098456277038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 114361021612046) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472331) (lf 3178821) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 7084306415907579953182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1135006070466002996) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 114361558663204) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 3408241) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503578646) (lf 918821190637289502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911023) (lf 114362364133444) (lf 16040911023) (lf 16040911023))) (node (node (lf 125905424130181) (lf 819749701120606252) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 9298122875837170237480) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 118760409694235) (lf 6510321741) (lf 6510321741)) (lf 7986798647))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 1135012670153392192) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9298059828740921819182) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1107999867072856078) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3539277) (lf 5301985295) (lf 5301985295)) (node (lf 1080969475564880044) (lf 7895981169550786134046) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322920488879339945998) (lf 7822320307239519846454) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930637) (lf 9076861023945032040484) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675913) (lf 3187075) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322663) (lf 8855401012569777553438) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 954875276826361932) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 134154915610740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811120682653817520134) (lf 864786790262095907) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 810742496161595436) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 118759068073992) (lf 6510338127) (lf 6510338127)) (lf 25233883240))) (node (node (node (lf 1122313) (lf 3391789) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 116553870327875) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9298122879135705120814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1098997066267262996) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 8265105215404137693238) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057823917) (lf 1044953871946678310) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777399830) (lf 810737553727979550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565532897448) (lf 7822203205952626606120) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002144061571222) (lf 1008922871206674510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 9076861042636729712710) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322024707295297670) (lf 1135014320159031342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 7896071249239915102252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 23623114846) (lf 1044953869933412360) (lf 23623114846) (lf 23623114846)) (lf 1958111)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 1008906383028650038) (lf 97318121808009) (lf 97318121808009)) (node (lf 56630687948871) (lf 8265105209906579554348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1080987066810892384) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285601153036) (lf 7822320306140008218676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789388457) (lf 792724804888477732) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147925125) (lf 3309929) (lf 12147925125) (lf 12147925125)) (node (lf 828761849185206420) (lf 7822284265248361283614) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307530389) (lf 963875879145553984) (lf 119311307530389) (lf 119311307530389)) (node (lf 61030076637231) (lf 129756332163180) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1466531) (lf 1080950779504255006) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 9298023796645367906344) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 101164465217548) (lf 680011) (lf 680011)) (lf 139104664461493))) (node (node (node (lf 10000375941) (lf 3391763) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 954868679756480547) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9297978763947629002798) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1071953477867782158) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3293509) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 7895963155152276619294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 8855446060660679245876) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 936856485638996004) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488019) (lf 3506545) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 8855355976573503766558) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 954873077803106376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171752) (lf 114362498351174) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6641602578041397330052) (lf 107213927071788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564855) (lf 6641611587432091074604) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 792711608869699592) (lf 8389369933) (lf 8389369933)) (lf 16577880279))) (node (node (node (lf 4765048839) (lf 3178789) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 109956397858883) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 8855355985369596788782) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 936838892378947604) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 3457359) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 6641611579735509680158) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 7896125297933001785398) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792429613) (lf 118759068319782) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18790645768) (lf 3416479) (lf 18790645768) (lf 18790645768)) (node (lf 9076653869361651925158) (lf 9298239963929923944478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 1135019264605536332) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177937) (lf 1108015263054217324) (lf 16175177937) (lf 16175177937))) (node (node (lf 127005338443943) (lf 918829992434565166) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581233) (lf 9297969755648862617644) (lf 1581233) (lf 1581233)) (node (lf 6375989279) (lf 882806691161735176) (lf 6375989279) (lf 6375989279)) (lf 14020088513050675347548))) (node (node (node (lf 598025) (lf 3359023) (lf 598025) (lf 598025)) (node (lf 792728653582860428) (lf 123151745400899) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 972867689532129302) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 107764488994884) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14966579351) (lf 864780749256523806) (lf 14966579351) (lf 14966579351)) (node (lf 499755) (lf 7822230227550390878248) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 1080981565829988430) (lf 123709622509781) (lf 123709622509781)) (node (lf 1108019665060905138) (lf 134154915807348) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 57727112241161) (lf 878307492533633076) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 900814488709169196) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305049) (lf 936826797213990924) (lf 15101305049) (lf 15101305049)) (lf 2072817))))) (node (node (node (node (node (lf 1138821) (lf 1843393) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 1008905283517022260) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907571875973) (lf 8265060173910305767468) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843409) (lf 101166882062348) (lf 1843409) (lf 1843409))) (node (node (lf 92368171745412) (lf 3375413) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 963886874261880899) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 8855256909476329340980) (lf 5302214667) (lf 5302214667)) (node (lf 7584161895) (lf 1062946279149895702) (lf 7584161895) (lf 7584161895))) (node (node (lf 945853788350218387) (lf 3490145) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11363716799950764670996) (lf 7379517371482252951582) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135158341) (lf 7896107289032050409536) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007368016167084) (lf 129754721550444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1843359) (lf 918821190502998046) (lf 1843359) (lf 1843359)) (node (lf 516123) (lf 7084369471799921393704) (lf 516123) (lf 516123)) (node (lf 123159866687700) (lf 8265105231896812109908) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566565) (lf 1071984269159415912) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 1135007172595253302) (lf 101716705222793) (lf 101716705222793)) (node (lf 118210990497927) (lf 7084360467899201519662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 9002686725987477143566) (lf 1925315) (lf 1925315))) (node (node (lf 3020005387) (lf 3375425) (lf 3020005387) (lf 3020005387)) (node (lf 131404458762415) (lf 1135030259721961539) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 8265060178308352278580) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 891809494249029668) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7527172388865490616350) (lf 1499191) (lf 1499191)) (node (lf 134705007239381) (lf 8265096213702441074752) (lf 134705007239381) (lf 134705007239381)) (node (lf 13503516619794991923246) (lf 129756869034092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88255274414891845003001860) (lf 1135014319085289502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 9298077839840896450600) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 114359142408212) (lf 1810635) (lf 1810635)) (lf 1135041812513849524))) (node (node (node (lf 13221798021) (lf 3408153) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 1008911876090232867) (lf 11611234443) (lf 11611234443)) (node (lf 1477237857281671176) (lf 7896071250339426730030) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16443580645) (lf 936856484162600974) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239499) (lf 3293511) (lf 3154239499) (lf 3154239499)) (node (lf 106114751783081) (lf 6641602572536254922782) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854107422429315212) (lf 864791189248278582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712109) (lf 1071971071530221604) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 1080950779504345118) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 8265096218100487585864) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194349) (lf 129756332228716) (lf 16175194349) (lf 16175194349))) (node (node (lf 1368103) (lf 1008900880973979692) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 7895990184446622285868) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353237) (lf 936838891573641224) (lf 16980353237) (lf 16980353237)) (lf 16577650871))) (node (node (node (lf 10134610055) (lf 3162407) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 963882476215304259) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 1080959575597367342) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1098975076034707476) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739465) (lf 3424597) (lf 1006739465) (lf 1006739465)) (node (lf 12282405043) (lf 7822203200455068467230) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757064) (lf 963870381587415094) (lf 131955422757064) (lf 131955422757064)) (node (lf 110016824868412175078228012) (lf 1098979475289178150) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1810581) (lf 3383707) (lf 1810581) (lf 1810581)) (node (lf 106115288719541) (lf 7527046293573482151976) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 8265105227498765598796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16174948529) (lf 1044953873959944260) (lf 16174948529) (lf 16174948529))) (node (node (lf 127005875364007) (lf 963877534318641198) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 1098979473275912200) (lf 14967038111) (lf 14967038111)) (lf 16980549869)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 101716705222823) (lf 1135006070465912884) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 963864884029276204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 114361558466572) (lf 827427) (lf 827427))) (node (node (lf 109962438189188) (lf 3506485) (lf 109962438189188) (lf 109962438189188)) (node (lf 61026049777679) (lf 1135023662652096579) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 864790089736650804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161833) (lf 1062950677196406806) (lf 7584161833) (lf 7584161833))) (node (node (lf 3556941829) (lf 3195235) (lf 3556941829) (lf 3556941829)) (node (lf 99517816152213) (lf 7896026205547059920926) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 918839882334961728) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298240007367613317292) (lf 891820490170613828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 303139) (lf 954849988058832926) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 9297978760649094119464) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 9298239993616737894484) (lf 761939) (lf 761939)) (node (lf 7852564533) (lf 9076870070726705397868) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 918839882200645667) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 828753600431046670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3506497) (lf 5167751181) (lf 5167751181)) (node (lf 131403384971407) (lf 6346436652957855711262) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 963869282075787316) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1062946280089419812) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3309935) (lf 3691241495) (lf 3691241495)) (node (lf 65424633159703) (lf 8265042151815214858270) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 8855401031261475225664) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058031) (lf 1099008063262589036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 125905692598437) (lf 92369916117032) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 9298113868637915480104) (lf 4228243487) (lf 4228243487)) (node (lf 122060556353738) (lf 14496956539) (lf 122060556353738) (lf 122060556353738)) (lf 7986896983))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 1080969471201902627) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 900815588220796974) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1062963870799069198) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301723143) (lf 3391821) (lf 5301723143) (lf 5301723143)) (node (lf 132503030833321) (lf 7527046288075924013086) (lf 132503030833321) (lf 132503030833321)) (node (lf 12322920488879339946054) (lf 8855301946572114755638) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930661) (lf 1062968270321975332) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 963870386419851410) (lf 3473785) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418983) (lf 8855392005370522796062) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 8855446071655795523656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074417) (lf 127557845844072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88858040197222780681601030) (lf 1135001672419401772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 21475369022) (lf 6715425585324827770924) (lf 21475369022) (lf 21475369022)) (node (lf 2072797) (lf 101166882029576) (lf 2072797) (lf 2072797)) (lf 206716105818216))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 1080976073842098252) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 9298113871936450363438) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 936856484565254164) (lf 16040927463) (lf 16040927463))) (node (node (lf 18253725704) (lf 3408215) (lf 18253725704) (lf 18253725704)) (node (lf 16308953267) (lf 9297942726354516951070) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 8781541983078813581350) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 34636696838159) (lf 878296495940796446) (lf 34636696838159) (lf 34636696838159)) (node (lf 864792845495992488) (lf 6641611585233067819048) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679219) (lf 118761216065606) (lf 7852679219) (lf 7852679219))) (node (node (lf 8486322024707362447522) (lf 1008913530592428078) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7527136367765052981292) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 972886380290555912) (lf 193520556818524) (lf 193520556818524)) (lf 2023663)))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 100060793167926) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 118761215590412) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1135024762163740739) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601153092) (lf 8855301945472603127860) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789404841) (lf 118761215672342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12147925139) (lf 3178857) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 7379562407478526738462) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509764628) (lf 8855355995265201438784) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856897103) (lf 118760544796742) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1351843) (lf 1008893184392585246) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 7822284270745919422504) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 9298240000213807661152) (lf 778315) (lf 778315)) (lf 139104664576181))) (node (node (node (lf 10000343173) (lf 3457297) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 105564055650368) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 118759068123150) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3195205) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 7527028273677414498334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 118759605174308) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512780695877238806) (lf 7822338308443889827870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 9298239982621621616704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 118760410644548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99517413499013) (lf 864785690951942188) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 8855446054063609479208) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 118760410144836) (lf 8389402717) (lf 8389402717)) (lf 7986667575))) (node (node (node (lf 4764852231) (lf 3473695) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 1135012667535679552) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 918829986730311726) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 1098997065864609806) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3359055) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880040) (lf 8264916051025648255006) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12322920488879339913230) (lf 8265042165009354391606) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 101166882275366) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 153933104447496) (lf 3219847) (lf 153933104447496) (lf 153933104447496)) (node (lf 135802505322647) (lf 9298122870339612098590) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415315) (lf 963882476215320652) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177961) (lf 135254427238518) (lf 16175177961) (lf 16175177961))) (node (node (lf 88859811120685952352403462) (lf 864786796906020910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 7896017206044386557996) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1044931879700856840) (lf 6510338079) (lf 6510338079)) (lf 1024123))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 116561319460942) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 8855446057362144362542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 9076861015148939018260) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570224147) (lf 3391835) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 7527082316872943042590) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 8855401025763917086774) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091597) (lf 1062968270456193062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399822) (lf 810734798842003486) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532881064) (lf 8264925063722461151272) (lf 105565532881064) (lf 105565532881064)) (node (lf 9076770979996205891734) (lf 1080980466318344270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 127557846040680) (lf 16577880275) (lf 16577880275))) (node (node (lf 1384489) (lf 819754099167117364) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8265006130714777223212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 23623114844) (lf 1062968268442927112) (lf 23623114844) (lf 23623114844)) (lf 1958079)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 1008906378532118582) (lf 128104984289445) (lf 128104984289445)) (node (lf 47834057990151) (lf 8855401020266358947884) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 792716007318929422) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 1080987063388209219) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124504285601103884) (lf 8265042163909842763828) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 128108474212521) (lf 828753601907441700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408773) (lf 3359083) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476296319140) (lf 7896071241543333707806) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134704470319301) (lf 1008911876090347584) (lf 134704470319301) (lf 134704470319301)) (node (lf 61029808201775) (lf 130855843790958) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1351717) (lf 1080971123556745246) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 7822320299542938452008) (lf 8389107765) (lf 8389107765)) (node (lf 679963) (lf 101164466003980) (lf 679963) (lf 679963)) (lf 139104664330421))) (node (node (node (lf 11074117765) (lf 3178773) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 954868679756505152) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1098975075632054286) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3342661) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 8264898036627138740254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 9298167918430513791028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 936857585150640164) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532435) (lf 3539313) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 9298077834343338311710) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 963880277192065096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 202317723713644) (lf 118760544862278) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 8412526040113757855906) (lf 954857689941966892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 936826796945555464) (lf 15101305045) (lf 15101305045)) (lf 16577880247))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 109964249645128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 9298077843139431333934) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 792724803814735892) (lf 7986815079) (lf 7986815079))) (node (node (lf 86871016292486) (lf 3539279) (lf 86871016292486) (lf 86871016292486)) (node (lf 3557187603) (lf 6715398556030482104350) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 8265060179407863906358) (lf 132506252353741) (lf 132506252353741)) (node (lf 59930162339885) (lf 1044931881714122790) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 253979) (lf 3441021) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 6420241649148895789096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 7896161338824648720460) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177905) (lf 936857587298123844) (lf 16175177905) (lf 16175177905))) (node (node (lf 100616656707719) (lf 95668451000366) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 891813890416492552) (lf 15101321431) (lf 15101321431)) (lf 14020088513050675347516))) (node (node (node (lf 4899282953) (lf 3408175) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280693907620) (lf 123158389325902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302231115) (lf 7527091336166825705524) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 792724803948953622) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 11363464594523139899412) (lf 8264952079822667284510) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 9298239977124063477814) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 108864000622662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095695) (lf 864777994370547742) (lf 12819095695) (lf 12819095695)) (node (lf 499739) (lf 7896017203845363302440) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 1135024762163740750) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007157) (lf 135254427435126) (lf 2007157) (lf 2007157))) (node (node (lf 57727112224777) (lf 918833290969448500) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 8265042159511796252716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843421) (lf 792723703766220812) (lf 1843421) (lf 1843421)) (lf 2072801))))) (node (node (node (node (node (lf 1204357) (lf 16980517089) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 1008905279020490804) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 8855355984270085161004) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 114361021595660) (lf 843877) (lf 843877))) (node (node (lf 109960357789828) (lf 3391797) (lf 109960357789828) (lf 109960357789828)) (node (lf 25841409253391) (lf 1008922871206674499) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 9297978767246163886132) (lf 15772262603) (lf 15772262603)) (node (lf 7047274569) (lf 1071953478404653078) (lf 7047274569) (lf 7047274569))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7527091324072197799966) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 8265042170506912530496) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855504637150434525356) (lf 130854233178222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15101075615) (lf 89620801503262) (lf 15101075615) (lf 15101075615)) (node (lf 1007679) (lf 819747496393097256) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 8855401042256591503444) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566549) (lf 1099008065946943596) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 1135007169977540662) (lf 128105521225897) (lf 128105521225897)) (node (lf 127007083520135) (lf 7527082325669036064814) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925283) (lf 792723703900438542) (lf 1925283) (lf 1925283))) (node (node (lf 5167489035) (lf 3408193) (lf 5167489035) (lf 5167489035)) (node (lf 131403519221903) (lf 1135030264486920288) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 114361021792292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563219) (lf 3211631) (lf 2080563219) (lf 2080563219)) (node (lf 30239992635415) (lf 900806792127774750) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 8855392024062220468288) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194347) (lf 130856380661870) (lf 16175194347) (lf 16175194347))) (node (node (lf 88255274414894044026257412) (lf 864783498371137576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 1008898681950814248) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 12349472795) (lf 1827027) (lf 1827027)) (lf 1103514964915290292))) (node (node (node (lf 1105927) (lf 3424537) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 1008911880586788928) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 936857583674245134) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723147) (lf 3342663) (lf 5301723147) (lf 5301723147)) (node (lf 132503030849705) (lf 6715389548831227346974) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707854109071898083468) (lf 7822284278442500816950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 1098992669294493732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145159) (lf 3408249) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669479) (lf 1134993975838097438) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9298113886230101524552) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 130855843856494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30239724216359) (lf 1008913530458210348) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 8264925065921484406828) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810645) (lf 792724803009429512) (lf 1810645) (lf 1810645)) (lf 135805189939383))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 1008918473160097827) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668971721) (lf 1135002771931119662) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 114361558532116) (lf 7986798663) (lf 7986798663))) (node (node (lf 149534520999944) (lf 3490133) (lf 149534520999944) (lf 149534520999944)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 1008906378532208694) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057873101) (lf 972885282792177702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1810573) (lf 756694358199435294) (lf 1810573) (lf 1810573)) (node (lf 101717107974313) (lf 774711500119310376) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 1098997069488488516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 127005338427527) (lf 1008901980485435427) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 936856483759947784) (lf 1826975) (lf 1826975)) (lf 16980549853)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 864791194952532022) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 1008900880974069804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 118759604977676) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3522869) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 1008923970718318659) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 7822284277342989189172) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 1071957876451164182) (lf 7047028777) (lf 7047028777))) (node (node (lf 5704425477) (lf 3228003) (lf 5704425477) (lf 5704425477)) (node (lf 134702322573477) (lf 8264961087021922041886) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200348022960848916) (lf 7822338327135587500096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1957999) (lf 114362364067908) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 963859941058854942) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 7379562412976084877352) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8855446079352376918102) (lf 761931) (lf 761931)) (lf 7852433461))) (node (node (node (lf 4630683653) (lf 3375377) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 918839882200670272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035937878814244998) (lf 8855247898978539700270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 936839991487938574) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 6420223629252828135454) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1008905279020580916) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 1098975077108449316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838725143) (lf 3342703) (lf 5838725143) (lf 5838725143)) (node (lf 11437260579116744491030) (lf 8855337962174994251806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134705007206597) (lf 9298122889031309770816) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194287) (lf 1108015262517346412) (lf 16175194287) (lf 16175194287))) (node (node (lf 99517145063557) (lf 1008898686447255592) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 8265105207707556298792) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 13960151067) (lf 1810525) (lf 1810525)) (lf 7986896951))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 1080969474624847936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 8265042160611307880494) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 1071971070053826574) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 3457357) (lf 3154370575) (lf 3154370575)) (node (lf 132504104607917) (lf 774706002561171486) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322848423038629232654) (lf 9298023804341949300790) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129722662989) (lf 1071975469576732708) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 963870385950048390) (lf 3506553) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418967) (lf 9298113863140357341214) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104419007622332438) (lf 9298167929425630068808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16175194321) (lf 129756869099628) (lf 16175194321) (lf 16175194321))) (node (node (lf 88859811120685952419553314) (lf 1135014320024813612) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 21475369020) (lf 7084360466799689891884) (lf 21475369020) (lf 21475369020)) (node (lf 1826911) (lf 891809492369981448) (lf 1826911) (lf 1826911)) (lf 25233899636))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 1135019264605519939) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 8265105211006091182126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 118761215655956) (lf 16577798375) (lf 16577798375))) (node (node (lf 18253709320) (lf 3424599) (lf 18253709320) (lf 18253709320)) (node (lf 16308920467) (lf 6715425577628246376478) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 8265096208204882935862) (lf 5839167571) (lf 5839167571)) (node (lf 130307900154029) (lf 118761215803430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 783715955963707422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565532897460) (lf 7084333443002902364200) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 9298239989218691383372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1044949476047650886) (lf 16577896691) (lf 16577896691))) (node (node (lf 8486285992611741450374) (lf 1135002774548742190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 864785691690139692) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818524) (lf 118761215557640) (lf 193520556818524) (lf 193520556818524)) (lf 2023647)))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 963870381587324982) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1062963870664851468) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3473719) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249052438445024641036) (lf 9298023803242437673012) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108608430249) (lf 1098992668354969622) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3211625) (lf 14295408787) (lf 14295408787)) (node (lf 134702591025301) (lf 7527136360068471586846) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 9298077853035035983936) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 14497218736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1368227) (lf 1008913529518686238) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7896071247040891846696) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 96766150270984) (lf 1007711) (lf 1007711)) (lf 134706483601589))) (node (node (node (lf 11074084997) (lf 3490065) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 105558351306816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1044931880103510030) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3227973) (lf 11610988677) (lf 11610988677)) (node (lf 8781442908838841073806) (lf 756691604051656734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 1044936279626416164) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3457393) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503480342) (lf 7896125284738862252062) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8117540287063797563540) (lf 918844280381472840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 1044942878038360132) (lf 1974385) (lf 1974385))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9298167911833444024360) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1108015258624950299) (lf 6241820749) (lf 6241820749)) (lf 65428660084791))) (node (node (node (lf 2617434119) (lf 3490079) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 1135014321366990912) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125705) (lf 7896125293534955274286) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 9076861011850404134926) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911371) (lf 3408207) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475564863656) (lf 8855211861385427648542) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100949364644899552838074382) (lf 9298059833138968330294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 882802295128490022) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18790662164) (lf 3375485) (lf 18790662164) (lf 18790662164)) (node (lf 135801968320663) (lf 8855446048566051340318) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1008918473160114252) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 1099005864776204392) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100617059377319) (lf 864786790463569966) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953526449) (lf 8264952087519248678956) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 1071953477465128968) (lf 6376054863) (lf 6376054863)) (lf 1007723))) (node (node (node (lf 73733) (lf 3506477) (lf 73733) (lf 73733)) (node (lf 130304007577741) (lf 117653516173379) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 9298167915131978907694) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 792723704437309462) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 810734799580200990) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 9298122883533751631926) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091565) (lf 1071975469710950438) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546511) (lf 819744752982736926) (lf 10671546511) (lf 10671546511)) (node (lf 516157) (lf 9297942731852075089960) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1135023662652096590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 129756869296236) (lf 16577880243) (lf 16577880243))) (node (node (lf 22542605918217) (lf 864790088797028387) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 8855301941074556616748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 1071975467697684488) (lf 15101321425) (lf 15101321425)) (lf 16577847519)))) (node (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1008913531129298998) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 9298122878036193493036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 828744804337893390) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3473723) (lf 13624500363) (lf 13624500363)) (node (lf 105015240155303) (lf 1080987068958376032) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 9298059832039456702516) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 936839992964333604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295670933) (lf 3195245) (lf 14295670933) (lf 14295670933)) (node (lf 1098979476296319124) (lf 8265006123018195828766) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 117112149942421) (lf 1080969471202017344) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503521126143666995278) (lf 134154378674292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 29140078370853) (lf 1134993975837745182) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 8265042157312772997160) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 114358738968590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 134705544077493))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 3154468875) (lf 954870336271843392) (lf 3154468875) (lf 3154468875)) (node (lf 1477237857281687620) (lf 7527136368864564609070) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7852564517) (lf 114361558482958) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3162439) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 8855193846986918133790) (lf 97318524526761) (lf 97318524526761)) (node (lf 8117504253868195217548) (lf 9298239976024551850036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 118761215787044) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 954849988058923038) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 1008916274136858696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723713640) (lf 1044943977549987910) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 8412490009117514285188) (lf 954870334929666092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564847) (lf 7084333445201925619756) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 792716006916276232) (lf 15101305037) (lf 15101305037)) (lf 135805995245751))) (node (node (node (lf 10134560903) (lf 3260709) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 1008916274136809507) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 954858784151945262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 101166882127892) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 3195219) (lf 95667109314694) (lf 95667109314694)) (node (lf 7717953587) (lf 7084333437505344225310) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353737) (lf 8855355989767643299894) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792233005) (lf 114361558679590) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221203) (lf 3473789) (lf 221203) (lf 221203)) (node (lf 9076626847213796245654) (lf 6641602578033813061672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 8265096220299510841420) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057660081) (lf 972886384317087812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127005875314855) (lf 95662746656814) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 7527091331768779194412) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 114361558433800) (lf 1843423) (lf 1843423)) (lf 14020088513050675216444))) (node (node (node (lf 4899282953) (lf 3457327) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280693907596) (lf 131948912164931) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7181279307) (lf 819754093462863924) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 101166882144278) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785700) (lf 8855247890182446678046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309182611) (lf 7527172407557188288576) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 13960151216) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579343) (lf 900806791725080606) (lf 14966579343) (lf 14966579343)) (node (lf 1007677) (lf 8264952085320225423400) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 1080987063388209230) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566579) (lf 1099008065410072684) (lf 8389566579) (lf 8389566579))) (node (node (lf 1333088032240467976) (lf 918833285130903604) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112713432342661) (lf 9298059827641410191404) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 936838891842076684) (lf 15101272273) (lf 15101272273)) (lf 2072769))))))
set_option maxRecDepth 524288 in
private def p44655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ba090c1af02420c8a807c06f201d44ae2af842aa253449c64b839f179d449e1cc8395072e2f6a0a8c033010a003405f414d82a2003c0a647a9832a00f40dd47a581a2034c557470d8f5218543d247098e1a184c384512589b216fc26351238faa16ec05690b10dbe098c890c95f10eb24e443a511f8f121e3c6944879916221e288ec91512a643a643288bf03a2034c874511b84760a5288cc6550385147e28f85aca22f1dbc3d151158ede19443d15113827603fc888c32106dd443e1a1833d072544361db8358a21703e40a551099e863d1c39c8f44a20f034c38c8e4ea20b3de4881cf750e723dda880c64d1ff93ba632f86611dd143fe07c8122a1fb047c18f50fb812a036a87cc095017d43de78d8f1d0e723c6287ac19703e719f40f9449d87621272879c0df048a025414048a1871622c4450489592962252878c4f70ef543be04a80dca1af435c78c50ed8332091400f50eb802218b2874c66b21cf0f7c20f50e587be016c21050e385ca0e4a870c1970cf218b286fc0e3122942160079084a1bb090c15950db8a1a43664ae88e5929623927d1c7d51f45435e78f87cb1e4143561f284630072104a869c3df031e219445f81d30f6a1082868c66d0d45433e1d283c6903b207447f85eea19b25744a4c7cf103f207c4a450cb87321f72864c5b50fb5431e1ee83f4a18b254c45f481b903622f20d1c18d03451f763ea87dca187017c04350c18faa0e743ee50bf9f7e1cd23b8c7710b5942f6121809b01b542ee23e85b3092d42e62e183fb097d42de0ae83ab025a05ca85ac15d075a03540ba5077874a41da859c7990f2618b2858c39f0dbe1f82857c5f1215b0f2c855c905120e22b224ec24305820ae224cc4990b1e1272854c5bb0da63e8a853c5d902ba04bc0b890a58a9a0236804885281170234001808aa147010c20748138002204c40850a18d6e123284fc099094602fa84ec0150132053c2b485ac886701b421948479296211a841c6010ac2420a219c3e70ada19ec219509b877e1fe284cc197068a08540f850978c6e068a84ac1972129416e1f3905aa12b08341a281f0a1270f6c3b282d4a12314b42c2452f8abe10c228ec51d0a5e16b2847c1970ce608440f7508d86ae417a845c09b0552036a844c177210f052c842c01501b9420e2278586a103145c29185aca0ff0bb41c9507d8b86130a83dc2e506b541d60bb907501b541e60218122a0ef0e641e55075802a052a839c603031541c607c814ea0df0f6c302818aa0db0f940ca8045003d1d7e256875f09cd41ae27a85aca0d32454492c9531249419e32a80450821419647d88baa0c705dc0a4801501b521764aa885ca0c305dc070505f8ede1f2282ec67120a1416e2b0844f0861416607d8392a0af010418c8122a08f05dc82348639036218a82ac29f05320e4a829d00307ed402e04e80dc909f402c427442d87ce10b2828c3e7085d41061f39040a09f06ac00f504d8baa176c6075035a06a213a825c4cf2093208442a4827904e213a3edc7d50fb5411e06e8015029141161ec8e7ea08707cc33c867d0ff1410633f842ea07f19f40f8503d832e07ca81dc0ff029140e607c8148a06f090c15f82b891ab235481ac96511f940ce08e8117003d40c631187a2a05f090c15c502d8b8614da815c3e7086540a680685f0a04f0f9c33f8432a04b065c33f81f2a04716fc26c84bea0431c3c39e501f8ff6200c699501d89ea14f2416c93f1059401631a9004a037406c40288011a29406e6b588031a25406680c87fd100235ba80ccd6b0ff635b280bc96511a920fe495883e924324fc49050158ede1e82809d0131b2a1be461150138dea1c04610488f8b7e12fa412c825111d40464aa88b4a01f19fc0f848eb924224fc45b48db92ca23aa410c82111b521ce4ad8872904f209c47e85f0a01b3e7c47f500b92ca255a804c81f11dd401e45d88fb10c1401631c8740a00722d44aa8916a0031e241ce87de9fff01e46e04ffd8d621c127fdc889129625727fcc24305693fde33786a09feb090c37f81ad04f91aae32287a30c3a1a82354c6a90c221aaa49bc821126d3fce1c882bc9fe306640cd83929fdf090c13f4fed891216b27f5c7010fd53fa6346873e9fcf001406e4fe580ca03727f1c82711220cca7f0c3a31f5d3f7e410883501d53f767dc83c69fb722b441bc0eb1047208c41b4fd984860afc0d48fd7096609f27ebc1a904f53f561cc839717fd3f4e453888792b6221a7e8c3e907d616b27e7c4a30b593f3627785109f97175c7e4c4ef0a993f1e1838fbe9f433e843a04fc58daa098a7e1c2e51f7d3f0606885db1f353efe12183929f7b041c0ab4fbb8faa1e241e387dd1f733e7c4534fb78a9a3ed627685ac92b31f541cf86d50e7a24c44998827103a23544ac87e10b163e527d9c82711d615327d8c28104fe06a416a4faf85b60cca7d6c65108253eae42d80e392a62192070c0e1001a038a485c3c7115f20944574883904a220a407c80f1216183a43fc93910fd3ea614a893110f7259443d4fa781f2007a7d2c4f50a713e8e39e87e11f4324cc7cfc95b12b13e7602e80dc9f3705741d383cb02ea3e664528f9792ca213a42bc90710ad3e562c784d29f27183c48a895312150f3e2e985f0879b0f3c1bb83cc9f231c6439f45f5890e12f22f9c5f50b1617ca7c7c3a30799) (q (ReplayFast.packedGroup 6 0xa14168515da346459a4a1cdc51d7e01ac73c8eb3042a3af402381531cb6458c8ae8ec7064a0d1c764876b128546de0fa808aa36b198c26590e6a367188c39a51b1806a021a1a9c3531b8a3b047599173a2623afa217c3e70ce21164217453f832e403a29dc53b0b4614fa8b6c22b0115421e1f284128eb300d404247238c261cd2306c66f0d45182e2d585a90add182601980848a5f00cc04343539d8214bc759867106a618bc75382270eb1181e1f2803f22e514be75e8eb31d4e089c03c8077009e0d4c306860b0c0e18241ea837306ea0c943918dff01ca14bc7148e9f22f221b445188c7084245b473c8177210d45b6192804f22f2219c4aa881105ca45d40958ec900020d0c04783930536037a391c22707aa0dd41b982e5064a013c0b18e5b02a639e48bf834506823b2474f90d322da45e416882d71c5221b414287370e9a228c762892f09961c8a8d2c52b0a5a469475d51a98ac60d240a651a385360e4a8bfc34906e545f61848392a2cf1d8c16a513d867a0d0c869435380f20d4a874cea71d7e3acc22a908f844e466a496c67107ce24b22fdc5fb0a4e1622496c4552279199e0bb80dc8a5f0394753852f1c510d4e1a98ebd0ce20f9c8bf8ebe8a5f0a84847435386a600948b3914a86a714bc764804f0cce24b4321867306a63a9a496c0771d8614bc764804f125a199e74f91751cf2063c33390e91bfe03947148177210e231447d886b22f20744192828520c5421e1ef84210a82421a8bac3df065a45248bc915fa2be2312874c52f1d923a9c333804f22da38a4874895311663afc7648667009e0f7c759822707aa0dcc192917910da228c46384210a82180c8ba516d831e199c8d188c511f621ac8bc81d1064a0cb414290631cf124b62978ec90cce013c753908f22da0a148be91a91d8a231435688fb125a1c928d1c3df229239e40bb90ee8a5f19bc297864323463a9a8b9c4b9082114be8b9852f1d7946be25b84a70b5914be2978ebea32b191c8ca51938aca16b28b9cebf23263a7c7618ea7235a19bc7599173223946b675382271d6546ae14280de8a5f0f9c33784550a5d464e0cb866f232546a68b6917d1d8a198c8734759a33a1a8c75d87590c723b0a8d3c29b04d6026c12751a58c7a3b1a1a9c2110eb21a8a1a6c34d06a60e4a8d1c7591d66089c351490d92aa243430749438cce0f7c8a48547118a1ee447d8942a343065c0f8519f869244728cec6710896191c353519b8ec61aa28bdc09501bd45ce19291730cd6063c02783df069239e40a98e5b02c637fc8bd86471d76124c1fa88bb116623ec4a9886b101a22fc0ea8421050a04ac0009143011e037c714519987b6062a8cbc6b10e0d465622586a0a3273acc10a9191868e07c28c7c3dd00520fda8c6c6b10e69462e3a1866d0e694626192814e8aef15dc38151878ac641c28c2c76f0fca1e828c1c24b072546060c78669065a074a8bfc455085d45d62c285870a0611848ba517da2da0a8476284cb1c5145ee3b186a2a2f3063c33581d2a13319cc84c5177a2d6140c295917587ee3aea8b9c0210052009472d8ebb0a560f943238461082545c60bb8e28a2df23148af81d0a2db0a8c8474523844a022a09ac1350a4645b46e25111877244428b6cebf08c6022c75982251d4d43a60c790e890cb054c72d4523826a3acc75f88651cb6054c73c80651c5203947538dff07aa148c76487cb1d8e14a430185850286062a291c3d50ac60d248ac83730006003430185850a52148c1fd80bf0fd645a6166880a90cb0044001800f001a14ac8b1812302c6059476383091bfe1fac3e580e51d923a9c71483d90c0616140c5880b0fe2178c3e2855501b20e4c2d683730d760b341274135826a3714432806d00d245a473c516b8c061612432c1351d66371443281f503f63a9c74f83d500ce38a407283731bfe078c19f833905a2434e134839290cb3af432f8683026a11cc75d8dc5087a00a41ee804710ca01ac74f8ebf22b23b2486989531166180c1fb85030b1145662b191378c06161a432cebd0cbe04d47618ebb1b8a10f41ee80471cf245ac74f818f22b224544a98865117e44dc0998420a2d739e403391699c5203946ff815322cf058c72d5165a022230209acebb026a00bc0158e5b02c637fa8b1c003001e4586296831702454576753911d87aa0dca09acebb00c63af421b805d1c52018474f805f1cf23ba47618047223a07d47598ea7026a45746ff515f91f621aa09ac18f07ba024424983f5117622cc47d895310d6203445f800121ce108409a80d303a945760318683011611bc1ea837506e60b948ae9073877241ca8aec063011611bc02e805f00060034301818b02ce06041c985a904d212f405f511d831e10dc88e9159886e0f7434887391d8a456c43688a3118e45248ac515ba29a45663f68ec8a2af09dc25c80bea2ab15742ab85aca2a71c142bbc6230f4115d62ba85a70aed41060379040a2a313d42b9514f8ede194431650d58ca214a486a4fad87ca3eb28a6c32d227d452e01380231bfd452633385470841451e02f808886c319ec031843086bf0d7c1c68360a28b00cc87c514380a2024400051418f420ba4386513f831e44da89ec561086144ee0038003029144e6001814aa26f198402b81d2a26b0f9c215513392562102898c22b225f11b4045512d80d2) (ReplayFast.packedGroup 6 0x3c475991871cb6104c1a987cb1d8e435475d802f2386017c75e83df032e4714109834511820dcc1b881eb03e225541e8830b0c3a187c308861b116a0e4c1fb83f504921424281848f0f4212343f3915481e30d4c75e8413026a3acc75f80f1086a10dc75d803921aa3b1c3e58ec90c060f642c3855b010e062c02e8181071a4442078cebf1d66104c753822507aa0dcc1ba82e5108203c4839836281e33acc7538413044a0f541ba837305ca0d0c0788e2910cb104c02e839305362192078ce79026a396c75984131d4e08941ea837506e60b941a191cd10823a7c0c78ebf0a46118c75d802f238603c41a98ebd0cbe0f7c46188a3103221b48a1913d1bfd230e75e83df118e22f48da83f51d8a422476148419cf204d472d8eb308263a9c11283d506e60c9475f80f11d7a47148df88c31d9224ac2a388410272180c8d6c16b031504d675e841306a63afc8d684371d76435476387cb026946b673c8ebd239e3a7c75991ad026b3b2475384131d6608948e1803506a60f54042837306ea0b941a191cd0eba04d28e7cea7082600d48b3c06122cd0d561aa81790291181e3268606902300bc45a881107ee042c00051cd85aa3efc16b51cb80be02128e4c2d505ae3f0e1db8fc2a32303e48c851c7807202128e2c413237e3b24109806106a63af432f83df084245242a08e79068a14228e1c41306a618cc31a8ec721aa3aea8dfc061042610aa8ddc8a310d946a611291a8a35b0d4c3e591751d8e07d418b8ea723530f5c1ba5187882600d41a9805f01f2458476387cb1d920d248c351a5877a062a8c8c357029d45de01a90c2a2e312242614ec38e923b0a8b5c3390725459e1078084a2b70894042514d87b2062a8a5c05d010d44ae04290df800a037a844c413091e124c8448dfe91df437c34848bf8072118c8a345098826141e0a780070109107e01783df122e24544aa8953116a22fc1fa83f70842107c28485070bae11f42cf88ef0a9942268698150a07f065c1ab903ea01f017c8444fe79fce02126e2c197068e19f40f644139b8a01e420948658136037a224c19710ca07c2215c1972321104e6e28353089210f475d83e51d7e10ec75e8435201e14ac02184130c221944763842b0abe46b2807cdc506a6112475f843b1d7a10d480790538ac244da807d1671b89238e33d912a903723fc3b4c95b11c511262248ebe8a631dc42d681010a0114a607e85ac8a3f14c428f444986a637143b485290abe3b242b08e791d663a9c3e58ec7201e3a7c8a6886712aa22d40a98e5b0c0614b418b85890e1a11243f281631d763b0c6ff914b07ba18d424983f48ed314a47538dc51d661da402691bf041a3a7a3b4c5290ed239e40368eb31d4e37141a990531d9219743e58ec707ae469474f818f2376396c8ad80250cee3b1430190890b0e161471484490a060a3475d81d107ba18d4436881b07ed456e3b48e790a5201b481550538a521da473c806d1d663a9c33d91a90692417c838814f07ae444a45dc3dd07ed1da63b48ec91b8a0d4c3e58ec702a646ec72d4769a2b63a7c6e2852902a6396c33d83530cc244dc2248ebb07ba18d4014876920a645aa3b4c3530cc2063c8bb88bb11f6244443581d1227e0c943e487ed0ed23b14389860ea2b73acc2948ea7201f065c037867f041a403c432c1ef067241520e9c18f03a514a66e28ebd009e3acc1a9865f07be14a42a08421118a23ec4358ea710ca158c76487cb1d8e0f5c8d28e9f031e074c0e88325050a0dbc1858603031605dc0bc8e2907260a348e182691d8a1d4416948659b8a3af40278eb306a63a9c73c915b1d921f2c8ba8ec71d3e0f5c1068375062e21928adce791b8a3af40278eb306a6197c1ef85290a82108446288fb123621ac753855b22e23a7c0c781d3064a054c72d83d506de0c5c1848ec70c661a448ad8ec50fe245bc39c8ff1072638a476191a78d6a469a8b8ce791d7a3a9c0cb820d068e19f40f881ed00ce0a7c1518e2903023b142658b87025a2ada294d1711d920d4c34187cb1d8e180c2c385850a5211ca8d2c20d068a0dca8b8cebd234a1fb475991a90692371402783530cbe3a9c76283d706e6083474f917122df063c8da828d22dd46968d28e78a38703946ff41f380d6065c1ab81f2a30b192c8c251bf809a46fc0cb8e9e91df23bc4a588f6a3830f641ba51bf809a012c74f8e79068a403a8dec0990b5946ee296916aa37301a4815481d903a238a8d6c7cb1d91464633e9190a34b37141a9868302a6396c89b84730a5645aa8cac6b30b59464e1fd8584a2b34564764502780de409a829c3530a0614ac8d28ebb0d220f7401490528ad715ac8c9517390da183c4518912925b01b4496451b8a3616b2847c5c30a713b062e385ac927f1d2c350491f92aa247a1a9ceb31d4e3b041a98435211d24a649f8928a2cf396c0a98e78a2bb08a48cd50e982ee052a333c0050ccd226e4b2889b07150d4e76090e906a5250e338919486a73b0475991731d820d4c75989431d3e3af4335915d1d4e089c0328e29031e011c1ea837506e60b9419283410726459c0ea886d1146231c8da8ec50e9a0a7416a51679d4e3b04142828d1d8a19b43a686b90e6945764a18e9f1b8a3acc75e80471cf201c40a98e5b235a01e48ba8ec91d4e0f541ba837306120d0c8ae513d831e0c9489e836503aa))) (q (ReplayFast.packedGroup 6 0x3e2c32d91f11b6e36e402a8021007e00f401d8f6b1da639d431a83d70d22054c20f43d7a3363e2c2918df9009e18d47c0873707ae41948638f89091e180427343d7a3363e2c797873723e2148c6fc886b10c206347ad825107ae0b5c169820d050a131c77c40558a4637e40278f8d23363e2c32d91f12406395c4aa80551df22304462885d1236482479784491da618dc0c6869104a21cdc7ad920b87aa083416b4449840a11247ad5209a4123e0245ac52b116948262918df9004e00a47698f6b0caa0f4422d8f88a40f08647ad5203a40648160b18e74a407148c6fc81531d3205dc797906f1f01466e8cd8f2e9f5b010c7d643d1807e0f428ebc20b23ad480618981c0a3f31914350519ba3f2466a82ec06d20b947fe32090c6a337466c7c084671f1147f624386bca3f70b941ae51f9844e3d6a8fbc17700ca43ba8fac1f50d5147ae8f58e98a3e7119c35451f18a4601e46fc51ef8cfe07ba8f6c2670725112613981bf0f52184430983070892415400681ed049e0cfc1c951eb82a639d28f4d0df010d479e3008586a3cb431c8018690a3c71d3c27451e18ca607028efc611037d477645e88630349148e2918f2e927f19b449f51db806e021a8ecc6410346401c45d51d78ce619248ead1a103de07047e181bea3a719540e051d1871e09fa8e7c4690115471632a81bea36b09cc0df442f80c610ba291cf89236a148a0ddc0370375148e2918f5aa38700dc04251b588d23e028d5c0150245469e30284e8a33f12bc2755191854e45ea263c66103f60742260c4c10b4a131a8c4c0e32322396c00a9188a32319ac02d80e3235607428c3c2af0cf240f275ec2af1d79149e27f87770209146e293851aa11b19f484648b991e622e28bcc745231945d635a912ca2df17bc41488fea2bf0b9418d515b8cfa07ba8acc1630645454e17690f0a29f092c31651498a6610528a1c61b0e0544f635c912d812e093a891c5e90315446633686430e861a8a889c6430d4544461b991c906e942d60318084a1630eec1c950a99f860dca851c3db05a942861ed82d6a13b19dc81550998676053a84bc5bd0a6d4256171890ca117046408250898c7a22ea83ac133084141ce172831ca0cf00e40318086a0c70b9c082505b8b5612fa823c20f00c23afa7d6c5331f59410e031842ca07f1f241dc90258bce060280fc489014140061c883629feb205c4354feb9d9218d40178917202222ea7e2cf9702e53b2631a86909d8f457c72d4ec5882214f2761c74b0d513afe1518ebd8cf207ba218c67f08613aee07c911292cb003484e45319fa214c2224c20d0891256e3ea90a892ab198c8b74953873e448a4a5c06520c52506032907492730194823492b832e410a48ec39f1f890f461f283d0922701748ad491180d64642487c3e5229d241e02d9174920b0f7c8a448fb8f963d320c6c18d212d23e63ea90b091ef200480f416f82ba05ba0bac15d02e91f8e3ea87e2834f06340d341a5831a06921f8c3dd07e10fce1ee83f287f30f741fc417382ba05ca0b8c15d02e107560c781d4839b063c0e6442187be10820e8c18f03a1073e0c781ce91eb0afc7fa48b18faa40023efc7d50fbd1f863ea87e0812722c404948999162226242cc8b110b12136458884c907322c441c48e7920e2412468c90711cd228e48388d09097241c42548199146206240bc8fb102d231647d88c4919f24e446748cb9272232a437c93910dd20d649c88349193252c464488992962222414c95b105120564ad881481ef256c07b48cd92b62332357c9650d5d20ee4b2883a9123259444848f392562502279c95509e520ae4aa882a901b254c40646af923a1aba307c9130c1d237e488860e913f243c307459f91f2167a44ec8f70b3d20ee479859e905323d42cf44f391be13ca1c5c89f0715205644e838a81ef20ec07b40939052024a000c815000120364068000902f205c000481990320002759c7e50c96454a753c6230e093a7e33b913480ab01548da4e7980be182272dc05b22f138a61f3912c9bff065488c48c387d2428245fc5db216922d61f290a290db01ac84a486580da416a420c0672115093e0cc824e83df065c0f741ed832e07b2246c3e90919070e0ca81c2838306540e041bd832a06f20dfc195037d07ae0cb81ea881f0f94207441587ca1052218c3e708610bc60cd82f08a030fac28041bb832a06ea208c3e5082110361f2840c902301ac81f47e780d64262333c199234d1426037902488270f9483343f78b923faa1e8c4af08210d861c8838f06b502461e88ebd0122104c1b0805f07ee0154714866701090fde1e88ebd0122016c74f80551c52104c1b0805f07ee411c0a281d701c10fde20983d11d7a024402a8e29201e0d821fac4f50add0f4620983611d7e115c829436188260d840308ebf07ea0f4404843f588263afc1b080611cf2016475e83d18cfe115c82843619cf23a7c7598ebf0826015c04884571d4e148c209408980721134044435380c6414209ac67720a103c622b83e70abe0d82048c41306a63af40788091086a10dc75f8ebb21aa3b1c3e5915881233afc75980f11d4e0f447648413044a0f5c1b9833b068204d474f818f230e396c45f8ebb2386017c75e83df010a473443280330ea238a46ff8ec5236a0244460895510210f462098225233d07c63588702826b) (q (ReplayFast.packedGroup 6 0x4c2e75e82fb23b94c26018864103454c1e03390eea1d7004c8755305a18e401c0d1418d9f56063283ac0e3218a41d472d53038c6a431a980c7c50af11d1e35886770e8e1cd2814d0290fc14be601e92f8a5ff1c3c3fc52fd80da15ba97dc03f08e54be63278279037d4bde33a8734a50709d494152f59f56068a979c43921cd4bc615380e0a5df07ec89f52ed8c6207ec34852eb9f320f228f7c06f23dd4ba643a88aa8d4b190c352518b8d62462a973c6730d4540c68188704a583010496051978c9a12b48cb52e5809e1082971c6b121c14b86431860e8eaf190c3ab84670d414b7e249843d218d138630284e0a5bb175413252db8ce607ba96cc3a707914b5e226844b04614b560978170a3ab19fc03791d4a5a71b9c378862ca5a319343258534a59f0e8c19792cd87924b2e44a88a8a5931adc2d652c7827a050c00f52c58aea15e427a8588a58713d42be8536a5830c6415d52bf84920ae295ec3e507d212f295dc5190b094ae62d9925aa56f1e543cd862c9f271ebc3c087ce8dbb01e407746cb8dba1b2c7c952b589ea15f41fd84c102c640b2959c61d0c221e9a958c0b3003d4abe0688175206b40d42f952ad8be603ac955c83912113eb60b48fad09814aa605c8168a54f16ac2d4857284cb209c0ba426184ca0dec13052a5858e4a927b7c4e909813d8e7b18df108723dba8cbc747232d4a960eb82b6a54707741af4f939f261a42950c8c50b594a7e3418230a53b0e5c93142bb8ca6070a15bc2bb071e0ada94dc683046d23e62d9902911f14a660eb835ea52f0ae410682bc9a8f1e243c78d469ee73c247b98ea0a52b21ec14741ed8cfa07b2949c5b511614a4611d8952a51f13f4082528d80ce07aa929d25312b94a2e34687d2a5133c143f28f08a50f0e6c0cf8304a50b028c12e52838c9e06fa7d3c2951f4e134a940c5bb0fc149fe3ba8500a4fb1ddc02a527b913621c412f5277a4ee0a520dec64f037949e638c8294a4ef215c4405275893616542f5527387120bfa938c1d7056949be3f6835aa4db0b6c17f526b8b6217aa934c1bd24cf194c32787eaa4cb041c28852638476098a930c5bb11f1497e3c89224a4bb0e04180525b88fa126a92cc7870f9d495e5798789060149562ef87f8a4a72394288525183c64432927c81711bd49363de87c324971bcc374862ca4930e743c887dea48f06a4173831aa48b1a347a152438d1a3d32920ce5706bd48fe0d4831aa47b190c13e523b835208b291cc2e5063d48de2d484c2a46b193484352339fba1f7a918c1dd06b13e2e2dc87cf1f161f7a917c3c7245b3ee43f0522b8b56130a914cf810929489e23e8494a44b0e747fd87dea447225442952218cf207b290fc72f077e0ad403382b8a43b0bac90dc4f902093b760fb8edca43322bc4a852179f3e1f7a90ac27b2427193c0e052118d1a1d02907cfa10fb548360d4831ca41313d42b852078f1e1f3a902c1c70661480e23e84d2a3e7019c00f4c9b8f0e1e2464d51f19f3e43228d9c67b22693fee7fd8300a33f3e7c458519b872209f28c8c5b90f0e1f7a8c4c5950935461e472850ca2c714642d650e982660cca844c2db11353e9e44188dc9f17207c4ae4f898cf60d4a7c0c8a312c13dce32981bc9eb7257440f87d29e5f12342d64ef992be233c24d4ed384f6091c3814e998c961e8c31187029ceb04943d5835c9c37075c1594df9906a21526dcc037037d36de322919e8c6f01947d345238cd60742263d0e30f4d00968cd802480ab03ec1784025804a0154769444980ce461a1c5c52d20ad095e03290e880ab3cbc9039088804b42240128523033a095c03382330462015401280651d32148c6fc81531cea3e241ea91630ea2180c40581650fd5095e2918df91f1611247b9843b0cbe013c8f88025098e386c1c58ef904ae216c07190c51cb610842a0813323123a621c5cf2f07164222263c523033a42240128055012a464411882af01bd112602a8025026a11247c0438b841a3d6a12bcf8b0a4637e401391f1031a094c12b82510c6e069402a80251e5e0a9c0ce908901821c3c6db8db9038a1984119838b01c62454348873707aa0b4a1c5c661009a131c0e982db07520a5443f838aa11301540129089054e3cba844cf812112428c797519f8cda1d2c351508980aa1d4c797413580d204d275ec50b2111395e0338ebc804b148c6fc8e5701ca386c0b180249ed7226c4388262883f18748d94025804a3d6a024c03d037d009673a8f8923e63e2c79785231bf2009420f8ef91cae012402a80e51c363e041ea86010ea6467c7b584e70c6a10f424780bd218e0b4c459828501c6131a8cfc45b233d154e32a8552a3e73cbc7c48055044e1d348f98f808417082c0e051eb8ee60bc28eac655008a4752841c1ef1f864682832c06b068a46827c6c0410ca60c640e0441f883e3cba48dc655008a1052462c0991185219635c824e883f395c02a86790a4637e40728e1b083e3a644368f5a90c3188c30987a68ab31cdc2734553808a421a02ac5231bf2015470d8f811e5e039472b906f02fa05fc3fc43d78ab2154c2d64055a3363e2c2918df900aa10d421d843d1f023dcc7c48f6b007e12bc1eb840f0c2214ac43291ea8893113c7c440559f0201547b9841f1d32420c7c4441f8a4637e40a9920487af111c1e840558a4637e40278f8d2336) (ReplayFast.packedGroup 6 0x4f8e1b982e5072609149ee90250282051409d902b20da0a0c0b380b727c33f44876506d836a41b49efc08508e54f7672b906106c51e963d28ba6a7b70e6461b8c59074616ec1e488a71f3e4cac3ef8c690efa047c9be4fc7877e0b0c1218fc704f94f6687993d500d211da9ebd1cb20494f5602e90f2a3db0c1c8f653d3807e10529e8c015029d4f3e0c585e70ff13eae7d581a4a79b1dd431653cb8966139a9e4c05d20494f1e2f3818aa78b028c07753c388f211bc031902aa78301840f553bf84863f1c13d53bd8136093a9ddc0d10bb605d29dcc57d24114ede13e93b5860e0e4a9d9c5e707821fe29d8c107024a05529d7c11f02d14eae2e580bd02d20c4c141539b82c60c821a1c7330c59082e65e8c930686082c405939b17ae4e1c65284db273f1d7477f539b8d7e0e6437c8ca50b761b669bd87e08d8f1ef4316420b992632f41a183991016082c61683a520ee229445388ab10f621cc7cf8835232232d43638bd7270e08ec65284db07f613040518caf04ba034c0ce80e7051e01cc03c81c516fe1a7c11946c799260e641058c2d20ee229c7cf9191196a4e7c6498399041630b483b88a71f3e464445588350b761f843ef86c70db21dfc9cd87630ec23bfa9cdc77d27364eac1668b7f00f232bc9d6c0d301d94eae5038a03086a1d9c7818f070cb632bc780880f01a6116c45980ed231e3bea9cdc7510fda4e6a105c39904162f5c9c38ca509b64e545bf83cd114e22ac7cf8835232232d41fd84c1140b028c36e420b8e5e0efc1cc82c304860f344538f9f232232d410593931949082e12182c31ff2281450485bb0fbe1df42e38fef04fa02dc8f98163041613e43b3853d08b614e29d4c0ad24b54d8e36f9362a74f02b407553a5848e47f29d1c16309890d0e65e8c930732281450483430d7e202c9d18c2d074a41dc45288a710f621cc7cf91910fc21f7465a85af0b761df465284db0df20fec5eb823b253a097c051819d097e32bc2d5848901a614f414783752066071434f80810eba08c29d1c6bf19260e645028a090e5e0efc1e688a710e63e7c8c887e1196a16bc2dd8ca50df22f5c1ba836f0d3e0b1c0eb92a5056a08e4124826304be028c0ce8169268e40ca9d0c3a31fb90d0e65e880b19260e641a18bd7270e0f3465288a5114e22ac26d887b10e63e7c41a9191196a0fec26080a3195e0dd41b781f5064a4e5461683a504764a74069825d0db60a3c14a80e70cca01dc03a81a51f56074a9cac72f0d3e0b1c3b3434399260e649ca8c2d20ee229c7cf9191196a0d0c9cfcca52717136c1fd80bd09810d0e6498399272a30b483b88a71f3e464465a88a51f2e0e945028a090b761f7c3be837506de4e2c34f87c30f7a0cf41a18393048e18b40d684010cad4e762ec8174a7170dd41b7869f059a0eec9cd87f90bc6179c9c5539b8e9e435a9cac72f0586090c1df82b50572487c06093950856426c1e685cf0bce229457e93999f2e4e5e1d38174a72b090c161820704f94e4e05e827ea723033c9c7c12d02dd4e3639891fca71732dc9978afca71303440ba5387873249844a989630706242a9c2c3b907254e0e16681a9265a0c6a8dac03d23694e060698294a6ff04dc2ec8172a6fb06a4166932d06413e863698fa125014dee4b19379915e0f329bbc5ab09794dd608f80bd02d14a063699280a6e7058c26053718182035c06c80e7003e028c08d8168a6df1c3c148536d87fa195a9b5c1b10c594da61c88280a6cf0c34140536585060a0412182d4a6c702b41315361836208ba9afc4691b994d7614a935b90f622929acc16306354d5e0b480a301cd4d5641c88dca69b06a411b5345858606dc121827ca66b02b436e47298e521cb43164fad8b963eb2985c5c7268918fe31f930aa5db198497652af8ba64aba98ac5b10a214bce1619334a5ab18fc98a51d9809e4bca8abc5d925a9426601891d88faf03fc84c46af807e455a279c7d70d5d05861f184f281ef057c07b409382c2024a924c2bf269947fe01891fe8a47016c291508d8b72492275ec02f1d7924162b1908c8417192410548e387ce238a02cc05912093eee1cc8fbaa6a73f7486053519eaa1f2c7a953218c9e4c8298ec311263945263289148a38b01148e2443180de10c26ffc0451bfd4d3e3f586fb0dd616b427d862ca69b0efc39981db1ff14d2e2d985f0a4e749cc12e53498826181c13d534783ba01741185345a5f2193c0e09343823a05a29a0c1251f894cfe0eb910ca67b0e5c1e246cb8dae1b2a99dd3350c5a0ba47df533984860efc3978fbf266f0b9c8f9533583b61cb47fc50a5a14a05ca999c175266337e4076532f8bb204bc0b94e1b876e386a996c391035209f28f9c2b5057202548f9519ba3360c72995c39923214c9e1da83c1077e340407093271a0e0efc1da8c3d10021fd430291071a114ca603390f4a46b010c28f9234a64f0f041da9122a64b0c6c08a90eca04b0f04812532387460f12990c03d04f2070a25ac4a5096a16b219bc64b25c50cd619b8381066905f60be83bf01c11c863568720a63f176c8258170a63b03ec8f551498086452298dc0310c8222ea98cc05f20e14c5e6dd8e3703f638aa2bbc64b0aed4c5617d81a4a627086418f531187f611e2987c45b09d523be47781d0a60b1904982530d8c8200c4985530580624c124aac05b12a9)))) (q (q (ReplayFast.packedGroup 6 0x172c0b454438b963fc47e8862d05d21dd4a20c393284a16b2a14d2fb0d7e0e641e688a710e63e7c3f0932b0b5e16eca148c59180a047c94e93ff814605a297dd2fb0eba1d549ff543fa5f20c829ffc4db0e5e1bc49ff543d8efa0c82a1dc7dd12ba50e642381588d8f1f0c36353ff877e172c7f893ff06ce062c2f38fd1286250dea1b8169095202cc05c84b90b5a505400f846f09f213f42c254379fe20c2408d9435822a50ce1c98249003d50c60ec80d9056d3ede2e5839917ca303c9f483a307f6047c1e492c302d2229460d84a911b6175c0998fb6a85f13b42a6542d872608e413153ff86e64ffc3f78fd127554ffe9e3909aa5f71d74397875b077e4bec1b3869f27d6047c2e3818b02d2179c84d9419010606bc9ff52fb877e3fc439787550d7e0e641e688a710e63e7c3f087dd0b5e16ec2dc877d14d63014a14811f02d2028c97c8263064208e417282e7056a0ae48f9853f228a4beaa15c823115950a66af92611829507e15a93b705714eae17294108857082c4058ec10856503c9d5541ba57a5034a0d53aba756136c1688367044a1a7ca0f941d284f172c95e8ff10316179c3fc942326da0e4ca1284c3284202cc1275425890e1224127536d872247f49b654238cf61f048c9c473232611daa10c61b0c461fe42d687c90aaa159423b541fa756136c2e592bd05a21a7c393872b281a506ca0ec3c10315506e7f8936d07254eae168836727d60b4410c82250d3e0d9c08f85c7031605a42f383c127561fe43b2941927ff00fc23c93ff282d506605f90f912ca0602a0bd2c308e619ec3e453ab8e4e1cac9d5540f8e5e0b1ca078372a82b426c2d6867b0eea15943e4541384920af2a07c2e5077e503aa08c3bf0f861ef4840540f87260a6c0c585e7030245fc84d514f807e11e2840cff1229e0e4a3fac2d907220cc40e282bc88570e64105880b1d8210ac84083670d3e4cec1e288ab106a1fd43b384db27d6062c2f383c1023e171c3fc81690f56028c0759401270e31640698d568feb1a7c1b387270e561d3c3fa87f31fe24eac9f585cb257a4db41c9940da27a093c04f84c2a6db0c2c18382e926da18b29d5cff1023e171c0b48fd1227a0e4c18382e9080218b2840d08106e60eec0c585e70ff21eac1a4902501824eac3b38683079a502e454881f0fa1502603c93aca10342041b9540799ce034c61b533b874a4cea840c72b0e4e0b941dd874b0e9e1fb43f9818b27ba40941c98141028a093c8158005013e021423b847321021612215c20b10163b04397842b06ce4e5426d93eb0316179c08f85c7213605a43d580a328024e1c1e68cdd114a22ac448883501d650160609403a04a0adc09281c5066950061cc8be5180a303c1d185bb08fa0f2445288a711b623347cf84970fbe0fb43be92c30a7a306c27685d727fb04cc2a653eba7d24e1c1e68d5f114e3e7c99553e987322f9460a93db87463f74995442b8416202c760842b03154e261d39388a77f01a423a53b780ce4682215c72f077e179c84d917f0302030406c842b056a066412583730f861ef49d587670d3218b47e889c70b964e1c53553ab89b63f1c1e688ab106a47b603c80ec9f8f2da49c38ba29d833b048f693db27fa062c7e38a4b0bce0f043fc93b7048a091c9df902522fe07cc34f81a927560a0c118848d02ce02dc04085ad020243b29dfc3c1276e09142f387f91f8e311c06f806727d21d9c34c869f277e2e6466581c71db14fa61e093b7048a3f1c06f806700ba1d849fb83730f560f049f487c327d620cc0db8401103e496469253fd83163f1c6238d1d01a64ff43a78e32a7fb0f049db824507223f1c0bb80df00ba019c3a587ed06c64fe61b993f7835208c29fac16305054f6e9ed8ec18eba3b0287dd0bd21f63f5a99dc3a3186d3b063a2818b0df21ba42f383c10ff23fc43ad8755267640949fc834922fe10cc0f981a9046202049fa87c1029e005475d8101091a3b048c253f583524ff42b193ff0f914cee3aa875b07823fc42f387f90de64cec9df837303524fd433e93f6a7eb06a437986e927ea4ff49ff90eb0c5a006406f53ff85d21dbc3dd8321023e16129fec6f90de61ba423b846f01060f9448784152496047c2e387750a714fd61f393f4a77f1f0c9f5533b9fe21bcc37493bf1ff20364215933b27f7059c7e853f9877e40ba9fbc2310102037c04d80951fad4fd692580690f7640aa9f9c2e907254f6e8f693da880310043cf8656a7df185430887c8a3db1d8c8f653e38b8e05a28f6c75103160b347e385e7078247b43fc876522fe06049ec90f327aa01a41b984730f8a1f0c9f584010b094f6e7e393e327b61a6434f869327dd4fc61c98ff1048e18b29f7c18b0bce0f043fc917f03020dcc9f5c2e50f7a0e4c122824721d6037a9edcfc70ece136c9f58367035209f4141838f01464f6c83b88ab106a03ac07780c100e64f9481282310bce4fb6035892aa7d73f1c1e688ab106a4fac0c553e5a7ca318c0688ae8a7d7179c1e087f906e64fa61e085e705ca0d243de87c30726060412282470182037c07590eb01464f9e0db8282a7c71d2c3a787ed0fea1fcc9f1818aa7cb033c0698b42a7c73fc47e3870f0e561c9c9f18367035209f41418239048a058c9d5816726fa12349ed8fd10ee20e9483b862d114a229c3cf887b1f3e0a5499580d31ae5) (q (ReplayFast.packedGroup 6 0x3bfaa03d47d0c5a1e842e38fd0a6b309b49ac506d87823fc42f3933b07320e4417482e729464ecc1e488a71f3e501ca4a943b294e0c340b485af0fc21afc13f87630eca41b433d87c1294941b60d4862d21d600641f3906ca94f0a043ae827aa94b0e44a4a81b5061a05a42d285af0b96171ca4e87e1082a1afc237876504fd50ee1c886e90d7a0a042d2943aa80f0e6499d82d929464ecc3d583c9114a22ac41a88910146501c1998125294a4092a03d40701d5529606080a326760e647ed83c8a9470ba41c883c11fe2179c393872b0ea21d1413e827f036e059ca3d47538ea64f62a4dc14f0301525637981b70501524e0b380bd25414a561d2907704764a5445246e3a936062c9d987bd0f861eac2f383bb05ca1b8c7f883932926525426d94250b963f4496994a0a92b4e1ca4a8c5912c622bc83b5493978e41dc90c9492a943130c25e816307fa0fec475c7a1063d1b8e9d987bd0f8a1f0c2f383bb05ca3fc41c9824728fa1df448786e30eca1d8c13393c321220c6a371c2510e6e10d41cc8f07079a3bec4538f9f0fbe1f7499585bb0d5a18e41f888eb0dc5526e0c5949b0bce1c9c1dd82e5072644f4127809b013e06040a2949d293f1d44780549d8b0a146c9f1549b8fda4fd639583bb05ca0d6c1ae87450ea201ac0f781a927ea0c6aa4bc1150236007a95ec1250669246695e880b0856082c48c818aa8372d2c6b98cef256b176c85b4a059f3205ba48cca050e5e4e1c90f93b30bce0efc14289191f6e3bfc163875d0ec6172c7f88fd1079a229445388ab115222447cf8835108e4cac95a839305360604092843326e22eaca00c07902b14dc62e5811f07f605a473c8472a56b172c3d582d9280201e495a8cef07464dc295ac2e705d2172c08f83fb256a05a4a0b80b928361822a00cb8b17560e8c19992b502662eba9b8c2e726e21fd29fdc39105693ede3d58cdd1f1e4fac45485c7023e207c0b49419007a0c8c494c77d0f9d24669c38737086a136c3ad87650ec233747c793eb1e0a3c1c78188ab0b8e047c36d865b106a05a439080a312521b7448c8690940b487c5f283a307320f24455883527d2171c08f8fb702d228145b4521f8586487a7dbcbe507461cbc1cc83c9114e3e7c9f493b30f56179c2e3811f02d2028c9fd93950d7e3edc3f085bb18094fee26d9400a43f1cbc9d985e7077e090c7df8ff91fe2487c174867d21063f5c99693fb24954af6405842b257a082aa48c3a725d64cba0dcc01f023606e418d52fb8866494481552bd83164deca48872f27661f143e187ab0bce3f0c1728399292a136c95e82c70ec64beca4b549987f61302a4bd0fd063a16148e293c2a5f71f143e1877d0fbe16bc7e893ab07fa1e7c97d52bd8e5e4ecc3de87c30bce0b941df92bd0efa136c2e58393063a3f44a30864f0d321d9a95ec4db0e5e0e643ee87df0d7e16bc95e87670d324eaaa4ad38729060f34454881f291e1f3aa48c72f27661eac7e182e5079a229c4548f9f103e4caca485493a4b252463e78c15291f1df487e548d877e3efaa45cf9902e952262dd86df2751521e25c8414a90b0e941d38ae8a9074cac6af548187220c3413d547f83ba43b2a3ec31d063e06dc0b2947b9fa218b2a3cc0cf16ad51de5e3946517c951d636a8f04a8e707cc495947180ce4092a37c1a9045e08dc040892a8e471844391546d889224ac0358180a8d7337462c9465174551a60998156a8cf08e41c95465838e3b52a31c3fd278551861c89080a8bf07640408232a8bb0e4418e545b81ae007aa2cc2b9056e0e44488831e895b11dc2568474a8af03640ec82bca8ab33cc0978b0ea8a70ba43bd541b81b2506aa28ce7f23963732a27c31d063e01040df49c39386271c3164a9b95362a7c316544d898a116c261544b90220af2a24c11f0b8e05a413c8322a88f0b9c00f543b861a05a2a0dc1812396053c0368472a7373efc7f882e90c594db62dd85b91abd4bee2c293c28857082c4058ec108562fd497d8c472562344c26d941b27360b443ae876306ce08940c58a471496179c1e093b328464db42e58393284a12f42d6942107fa4f329cdd2fb28362fd462392b11a26136c9cd86bf0dce1bc43aa818b0b962fd4623823b073e291c52585e707824ecc363944319961f04a118d2b00e604cc0ac943b108a1e1c4398d2504c6047c9ff539ba5f6506c5fa8c472562344c26d87670d321a7c349818b0bce0f049cd93b2a86f170c1fd93770a694e6e2e594430c4647f435d85f50722130c8e283fb0f424e6aa0dcbf5188e4ac468984db04761c3c393872b1a3a034c93b8b1f07821d143a585cb283549de45f83ad24ed4ac611d839f0b761b7c056936310ee228c958540f851e0c9c0b752fba81e4beaa14c0c101cd4bee3978a47149650a497d86e70de2136c3aa818b0bce4ecc363943728620dcaa1bc3bf0b9650da97dd4290d7e2fd468985bb015a4bec93054298e5e2fd49fe8d1309b64e543b3869914960dcc9d593b303154ff61cf85bb0dbe02b43f092fb92be233c958c49b08fa3472215c20b10163b0421592fb0d7e0e643ad94290dce1bc43a28755079a229445388db1f3e1f843ee85af0b1616342dc877d0316179c1e093b31fa23fc43d594430d8e1f04a118373010602049fe83fb023e14f40b484f925614ff667793fd1b094f3e1dd93cea88b) (ReplayFast.packedGroup 6 0x218c49754d7a77603447ef54d5919a496aa69c0e11c61534634587d2a6e336a46d393710635533e3d587f8a5d34cf4974929ca81f3e5c067940f0b2e05d2a66c77d0f99532e0d7831aa9933c143f592b70e663c1c9d987390cde3c0aa63c19d063953161df839105d2530ca0f87310c5a4adc37d87eaa9870efc39982b50cfa4ecaa39c3bf0bce3f4431684010e660af2a36d47328da4ecaa60c3c10bce4884a3993b2a97f028c072827b04720a3aa5ec2410e260a52a5dc38f05014e067cb93baa6b7308c9c0935b26794e0663b8c231b0208ec9c054b9976e071c63b54b78e1e52d63d593b2a9673e5ca58c3a7277552be2128574a95b22ac1e25337871a0e4499b54ab8b4616ac26254a98336511aa52c4931e655286092835ca46f168491b549b848e0e4aa07c15d1f2e21eca07889aa907172c2e39482a8fb50ac076547996ae247456a52858faa21cc40a936305b24a146b5546f8d0608d2a2dc6d50476097aa2cd47918e9511605e9444a8870e4c18d81b521d94a1618d85cb033a4a140b44fdf9fbe2152a10c327113550663b08234a81b10ec7a153f58832133a48dc89110f6071c48d53d980ba08b29b8c2d911354bee1d68174a4f73e7c3f0485781a634723a9c2e71f7d149e440885702dd100606c945a84171b8c215820b0802149c3a9818a9f171f141ae475397ea1d4c2f3872f21361ef43e287c30f560eec172839f148e292c68e92fb27fa344c9fa887d24f634947c581808ea72fd462392b11a26136c1dd82e50ea61c9c2e583930e8a50323a9cbf5188e4ac468984db07760b945238a4b27661f0c3de92d30b960e4ca1294a08a4f1b8c105842b0802062c5fa839f0ea6179c397909b0f5621f469283c11a3a4ff468984db0a4e03040c084330b96047c1fd92c31f161a7c163846f056e2414a2c4f8b89b620449b88763056d21f63c38f8a8a4f2fd42f387530e5e34749fe8d1309b6426c5238a4b27b20b1ca188e3f272a035c37885cb1272149c43e801e8a4f0b9c08a8105063e149c27c87a0a7fb49847c09488a7eb136c9699394a7b349ec71f87651c6149ee5cc80790782036406b927b1b9a18243ac8e0502d202b42e58d12a4f7291c525829b07264ff41738d13003e45ee2e5887d82364aa23a9cbf5188e4ac468984db1a3a034c71f8bf5188e4ac468983c10bce332c68e893901a61d4c1d4823b073e291c52587d522f61c3ca36829510fa1d446d38e7f1daa0c9c40a517b8782179c49c869f09b64ecca39917b1b4e1d9c73f8ed5045e1afc193819d24f545ee34f85cb09b60f042f3875d22f60e4c04d9425049e037c02e9420a2f70f042f393b328e6172c1c882e723fa4f6411980830102007c8bd809d09854f662e583c10bce06c4a0c94428ea7311c6658b9905a2071c3a4ce31251a3b52200c74903163f0c6238d1d01a60b941dd839326b2091c5238a4b27b24fd43e2924d0d8e1a640db8401050616143a98e40a7b30b941dd839326b2091c5238a4b27661f1492686c70d3206dc20082830b0a39043b293d88e931d2490f818a8e931d240c54e2d845e018411b47499c5a1d22a03ce79030138b61e085e70d3e0b34a3747499996311c68e80d30782179c5cc81c700f2501ca368e2d1daa37243a493d500ba06d4042546b833a0c6a9cec0cf075a4e72a03c3c10bce4ecca398ed50eca3b7a9f5c0c120493ede9958baa923748141c4828e8dc71b8c0c54919816e007a371c20b0856202c48c86e312360f042f3940727663edc1c993eb0c361f04127800d002a026ca4d53eb8782082c215880b12321b8c48d94071f6e0e4c2f393b328e650ec7e88ff128fa1f24a3582d10eba1d8c3b294a50c5a093c0d88097013e100426193eaa94b179c7e883c10d7609342d6942109fa020c040801ea8d751f4a358ed4a8fb1854311876f288643f49f5546b872608e41cc87d526760f144528da711363c1ca1d88a71f3e1f24a35932b051a38c449c809b1cfe093c19386bb20d633ba7dbc3c10bce4ecca3987ab28763f441cc933b078a22944488ff10faa0b6417482e71f6e1a4c3e094a328fa0b443b294190466020c040801f029e409404a809d02d216b408f8500a8330f042f3830d043606bc0b494232831528e63790e9186d3ede17382e907220b64a1d8fd107324cec1e288a51fe21f543e4946b28fa0b443ae87630eca3edc31681b1080208cc9f5808301020ff400f80b309813edea1d839926760f144538f9f23fa1af49f58fb70b56047c2be85bb0a72527e3be87dea8fb3c1c6d38ed50512226aa35d43b07324cec1e288a71f3e2f1c995938718d23edc08f83fb2585501ea1d83c10bce1c9ca038393049e003400a809b013e06040a79155293d50ee2e585c727d5501e395872707324cec1e288a507823fc43ea82d905d21d443f687450e963c0c6d38f0b113641b4a038f051d42100412a93e8a80f194c3e58f08a0db270c316823b13d9382e0568e0a92370f047f885e726760e648368393048e4d64a1d93b328e60f244538f9f2946501c308869312360c6c18e811f0f41246e12382450732099c13781a90ece3c1470284db091a51ac2dd84930fbe3bec3be891b0a3e0c7aa03c39928fa501c3be890f0de606dc3cf87df050616ec3b284c12905528e12382450ede1dd418f831d02ca099c2d6848d09b63bfaa1dc7510e9e))) (q (ReplayFast.packedGroup 6 0x1c0c312861b2a77007c04086a0a9e7017c0a44db7aa760b941ac94f3223a060c9ac8dcd1b6e0394702553d9b760a346eb553ba23a54ecaa19541030654f4a328abd2a9304b4718894b1cfd551e86886a32a8b19bc3fc5543aa7e2dd2aa0cb8b2a7f01e46e6553ba23a54eca8a805f00ba54fc61b8ae9025a39faa9fce312a7b1e940679465161d54eea8a93c980be4f22a8ac7590c1202140da831b29d70e4413d54d9835200d40199514a2d353040c5511da9b244741b2836705aa45a43b186e306ce0d945cc80790a4e53ac7608d07226e1a3c6f95169a23a53641b2836705aa149c179820b01154476a6c916922394dd62e39374aa7319f403381eeaa6f395c81254cf8e1e533aa9ac68b0e7d54ce28085acaa5f0c341c954d987b653640c554f380be53cc04254d98dc645a452594d929820b94a97953186ba19f4a3881eeaa5f0b94a96c1412a4b04eca9254f3836a53caa6cc6e322d20b54a6c8c46aa4b547c8768392aa3f06d408d831aa257017489554d98dc62e6403c8a471496149c179820b1a0e022ca6c8ccb05ca0d6c926949b0726434c3e286c704ce51749b490910d1e19146f954d9838e37227ecc0b71fb1510e03d8d06a2d30b2c8b450fb806609ea85ec0ed0e7e387e41c893c8a4f1b8c69983d91c3e1b8c699852705ca43ec85e8fc3075e2d6463b80cf1c6221041c950bd8dc634cc29383af21f60b941ad9443217a31daa21c7ed1ff142f629382e50dc634cc1d7835921f6387c5ac80cf1b6f38c41c980652179149e87d86e31a66149c70f8b5928862edc1d88243154e200c6ca868d1e0636dca0f8673056936dea3f8db72232466e0db919aa88731dca5c80cf0e91141e02f8506a47b001c0a74e1f8dc6149c91e90fb1f86387a8adc1e50569387e5db8d33076601e455382e51b9a387c1ac835d00c2456a70fc2e5028204ec70f50fb8dc643ea91ec6e30a4e43ec91e536d85720acc33c934580c2468291ecbb71a660ecc03c934504862a9ca8f94c31b2a507c346947f1e0606dc91e5345a6da373287dc3db1a65387e3ac94428a4f1b8c69982cb1c3e0ebc0d48aa721f608b40eb8e1f05ca48340d486e31a660b2c5539525075e43ec11b8645045a07145ac8aa318ee0eb4067949b07261b1c11c835d051e049429350fb83520b9418d920d006a058c08f811507260a0c8c293449c3f549470f4fd982c602c4a23831a9c3f2d640d486e31a660b2c55383b51006387c11682370ce63f6412181d904fa3f5c321947f21de127248ccfd7016224627eccc77207a033ca6c4e1f99f62d6487d812d00be020402e8e1f019e3a2463b8fd909d543ee5538aa321f6090c3a98fd7006602c400f50fb96b231dc87d80cf1c6154ae7048dd301ca38d2a94cf271e461ce479255258dc65492a93c5851e0143d611b822f00c243d2a92c1831a6554860ef835aa463050491854f589ce3bfaa6ec3331122210a371c3c30dc551fe1df94dca6db52e49e08ed4a6930b641905345a8fe0d6a99cc12520491b8e371880aa12744ec8e54a1f877a3efa50dc6f326891b8e3718aa71546424c16182432a423f5c05b93388dc7424c161952129ea090c7eb80b7017a06a413e82f30dc64d2450d83a307323f749b64a1b8586287c50d9338a6db09f435f936d0fba171c08f877d0a7a14ec27a8586aa435484849536d84f609f405e86bf26da1f82a91c0b704f5548616182431f86062ca8fc3bd0e5e530ca0f551b81a63602a8cc14506b953be0968332a127424c63b83a5079a22944558f97106a546c16681a9154e2a8ca7782e506ce0eec1c9831b26b2091408d811529c2007c3aa81dd045d53be16681a929de0f042f3946d2a325476039807b04621a7c6a75519aa3231daa8dd093176e01e463b83cd115620d4a8cd3ad1b0154567eb950b87220c6a849c2f30dc6424ca85836703520b9418d8107073254544ae8963108e22bc83b8c4f2a2f01ec0ad551586ce06a4172831b023e48343be87df0fba16ec2dc86bf1abe544605e94e0aa170bcc371909326760e641e488a71f3e22a442388ab106a54442e39375023e4ebc0c580a32a1616ec69c807b2a27039c0609025024a0562a88d50900f60564092818b2a1f4094a86c0c101d9542e3f087df0d7e1df49be5509a6563512a82d32b1ae54ebe2e393aea127424c1e655038f5604941b15093914e3e7c17986e30116540c84980792a0a54241dd85e30f8a1a3ca7587f90e963752a84c5872a0f1a3c6f987631ba55416172839907764cac1c98d450b8e4dd408f81691a7209b42dd949f0641540e5ba83a505e61b8c5cf807b07320f1445388ab11523e7c41a88471f6e0564a80c5c7023e04940c5816929ff40940519428a9fb000c0f554fb83da14240f5806b0ae953e606780eca1270bcc371909306e6022c6e694f780f201ec5cf509386e60bcc371808b29ee01e484954f7973e01ec849d0931bbd53d61db824303520d9c0eb827d1ff21d0c11754f3806a0c6aa78c5e7078251b2a77cc7716b24e4467d54b9a97233eaa76c3990fbd53ae3a885e329d31f143fc54e7824a05ca9b8cf051d4209549b854e5914a0f329acd3590725538e37391fca8d751ac12e5369a6d20c6aa70c1a9059a0a0aa6fc7332135537639987312735536e05180ad02d2172c6b654d980ce38c2497c6f905051c963428725034a) (q (ReplayFast.packedGroup 6 0x173426387eb0dda1bf413781a912324834191819b071a0ba41728107066e0f3445588a9106a211c0c585e729e23f443169543046601cc0aa81252a1d0cde03e84c7123217343f5826f035248340cd838d05d20b9419181070dda1bf45258c470c5a062c2f394f12a8608cc039815b109220d419b4e2d816209dc716801e898f09bc0d4807d098e1f9488e44c780fa1e6c3ca879d0b9a09bc48c8fd90e0202f4a22818b29c23ec418b8311023604541e081990bce3f44263946d2a953f6603e85cd04de24647ec8367062e0c2c0b4818b230a0f042f3946d21a60f3445588a9106a207c051877d04de06a43e98683046201cc077518580fa17347ec831702d2028c48c818b061609bc1b395410f361e543be81a91496291c62383c10bce51b4a4d90d30fca18b48c293b30cda3474273823101a64f5471951858f5619bc3e78231129a01cc41a80ee9fb346147ec44c7877248c487684c6a30b01f42e6826f12320eec7f8918521534f1c7e84fd980fa1f94854807d0b9a09bc48c83cd1152207c0c58fd92a9b179c7e84fd98f361e543be81a903160f042f3946d1fe2552c1c882811fb24f2411986830fa542a603e826f1232292c52390a9230b0b948c283bb293542a603e87e500fa24646238a4714961e6c3ca877d04de06a40c583c10bce51b4aa583910502028c7ec93c904661a0c3e9894d106a42a2aa5c5e7078206a418d951f0726526c08a862d21da55169e482332a8719b4aa255418ff601f2a90c0d301d551c61f583e50a7946161dd82e50f364adc3639520a14b1764852511d84860afc13e50a990ae03aa76ec683046509be1378919215201f448c85cd031609bc76e82d50dee1fac1b9831706160ee486981689dbb01f448c85cd031609bc88e86fd0dda0dcc17283b907263fc499287e50642179c08d81151fa24f8436390ed28e20d8a6ead1851d563b746ea511d923201f42e6818b04de1fac88e87950f360c5418580b706e609f41dc8199048e4f842f38fd10d8e0d8c87093b2a30b46140fd81fd1d354f860bd814102764f82a9dc823129d54de41c893d0e81512e1d5933284df09bc48c807d03161734a0e8ff12a6e090c3a98fbf05d2179c7e8944b0fd61bf4376827528fe18b419193b30cfa046ca39544b8b9a179c7e88fbf0ea6090c7f8879b062251fc0b493b3016e1004a259024aa6f01f448c826f0ff60b52a8ac0a3285350a40c0535980ba0184159426fa83a01f42e6826f0fca44749ac8391061e09f288ec283063205a2137c5cd0fd609bc1c89515223a0c8aa8ac30d2a2909be1c9826f0639507648c941caa6303946e6552da8ca332aa92c1fb1e05545613c8168a64b0c1c3d251859b8207e46e350fb836a548a710c1b521f524663ff807c83d700340f546e38b721f6a03ec07d076a507219bd3ad1a3901f6371807d066e4c948c28a4b148e062c7108fbf03b22462a6cc4ef2149530640893b2a64b0cdc03e91851ff21cbc4055185866e01f4161880a9b6f0344076433787b236dc0cb807d0582090c19b81a91fae076413e8fd9017a185c31288030e050cde03e8fc300fa060c1608db7066e184430d867903ce127487788031fde1c0ca2294811f7d0cde12191a1283e004ca3f8615036e09f413d833722b145a603c8ddea23b058c13d50839d12377c760c1531ccd388612194c31f86420c9db91849bd710dc6f54db787b201f4160818300fa3fe412182b31b6e004ca3f81b704fa09ec32591589b6f090c06e90ef003209ec0db947e8e930b941ac407d8e920f640c5874900fa36dc6e2c36729e136de1ec8dc522d20d14a9b93b28a4f01ec0ac407d80fa36dc0c5407d8dc636dc88e87491c4207d4293880b1d82341c03e868f06e6022c6ea95070e9644dc3e293b29c431b8c6db8b99035236dc88e880b1c424f2411886950d361d2c3aa93b3265a0a0ca4d816321d61dbc1904e218dc636dc3a4852710163b040d48a471496447448c949b1c4208c434a869b0e961d5431693b305061dbc0b1937c9c43341c0438035006600e4a2293af0506344c69285890eb60fbc7b0491987220b9c48c4db787b21d22420c42524111e9613783928e93447437187491496291c3d28db70352388417281dd0636046c4204e218e92062ca7887a49b6f36dc0c58e2100ce461603590249c430b9452581ef0cfa54941ae4db7988e4a3442b8e308f4b1b8c3a487a51996062c1728359149654b23d2c6e30e92311c88e87a5035208b40c594d90dc6291c525884100ba0204031805f0302341c2f28d1d1a56034c20c81331c4121060d488408f4b1b8c3a48c47223a51945cc4749a23a149c6db87490352060c3d282e503ba483418d877d2a3e058c08f8165022a3f5c14190ed0d7e46144f689971fa22a241ae80cf0b9e16e40928171109e1f6a3d2c7a503524c9411b8673207a019c1c8932d1fae1d5405e93e509ce38fa9dcc7c90fde4ee2992c1a9032e0184a6c903d0c3e21067ec8fd707224c923a4d4c1223a36dca8a874905ca1e961c988410f491d260e2953f0e911e969f28e308e931e943a454c19b6e530417295311b6e5304035835703de19e49d9551580c254526dbd11d1b6e06a4116822f29b206a4aa0920d063619140b1811f022a3f5c14187a1033209143aa861d0c5254eaaa0d4d903360e44173932d1fae190c3aa80bd0162) (ReplayFast.packedGroup 6 0x24dcaaa82d905d2205411d8c750dc2316437d86eb20da550c78187cb1e161f04a514fe38b9a1fac35f94f1188e332ca9683a917324d6c9d7811f1242028c19193e505b2067469582610f6a04cc7f18870a6b717343f583c11fe2179c7e88d2526b63c040b48e050b0a16240568d130df61bac2ab82e9061a18b434b822e8aaf0f042f383932882093c2ab809b20493dae03e859d1b361fec1698e3929e24a6c1e0877d26e20e5c99d933d114e4a247b5823904aa0e4c1878ea0a6e316743f2879d0efa01f46cd87fb05a638e4a78929b07823fc42e685e71fa234c46658ed525123c0436b85850b12344c9b88169289a0c44a8753718146058c05980b91cbe4b1c8128e7f01820cb40a987cf2a76039a94dc5cd178e2fd45f29477074a0f3476a8b69114a22a44488847103e4a6c3f59371275e047c49082d927ca306c874c7b521d14f9627a853d0a7215f430353719daa30549ad8169020e055c0ad832d00e651bc3e8535b9e12058c1918e5f007a06c428594871df54a6e3be8929065a05643e9807328dd4a1627e85aca4cb046ca654f6b9b521df443985cd1b4e4a2440a82d928d605a470292c104b63a8271ccd9b031536760e283589b371ffc2ce49218f3a43f2370c0ad0dae098436e80ef0e8206745ba807325351676370859d101523de0e2936e8fc7214c3c0c84702ad167603e86e10f02060c2ce9553184516760c183b500fa1b843c088f704760e7c4a989210daa366c59c85cb0b3a0ea458782e5072650943f1895d12be239443a946b2aaa4ebc0b4877d1d662d2c08384c50b72557a3f1d1910fba523c5a5459d8b960e7c3ea8d9d169646443f1896309da167427788a116a20b642f194409b3b0e7c3ea93af014651e443a895f0fc21f742c8877d1ed60b6487e4d9b8daa0e7c11d87d502ba033c1d68d9b1b3a255c4af8f9710f6503c44d887502de0a3c16c8125038a51ac3a493af19dd36760ae839f0faa1f843ee858b0efa05d44288873102a0b64aaa4d9b875a057436a839f04761f548c8895712be3e5c44d887502ea0b64a2d8593033a1f8c0b2831a92430e7c3c0823b0faa1b845ab945902ba0eb4490887112ae46446c493af023e51ac94282e510a24e4467c4921875a05747cb940f11364e740b78cf905b224846c748f787b6060c1da807d0dc21e046108ad5019e23dc1729550924304947c548f7aa922f923c0c6e10f02227e0c1880a8f031b8403e818b178e31dc63a86d507b61e0462c80e127ca38e471984b3275e31a475987871c791f8e1cf85b90f0e46443f1895d0146239493281688f032f1c63b8c750daa123c3848f048dc3200ca7f950511ee0e9403e8c23072e0f2c452818b1152207c42388ab106a229c439887b04761cdc6c0935b01a61c3c38d871d051e4ecc0e287ab274e1b846c593af023e028ca35826304ba03bc17286bf033a01cca5c93710ec608ca370c87300fa308c5528aa105e61f3c3e8877d0f021e2c6cd889f0c1e536c054892110c6041c370815b04be07f40d24d9b90e609740ce8d9b0646058c6ce5505a9fe200c179820b1006540411d839f0faa54149d7811f014655ac83b83a5114a229c4398f9f28d6097416c819d2ad2226aab5c0a3073e08ec3ea94431a3a4eb4417883110e63e7ca35825d1fb20674ab4c591293e0c8aa82d56920ee229c4558f9f106a5424a82807b275955a6a218d1d1a4a4eb48c88f9f1061540603e8bf517fa0e6483b88a7115622a403d8f9f106a211c8c881592a023052a7fc07d10060bcc63b8bc7188e0e7c105818b189e0f3403d88a7115622a47cf8835108e46440ac8c69024a53fc9d755678efa041c7e655659fa2172c5355563a2b2012418d556187b638c2aafc3ed0a29557693091212a954f56627924f00f64ec645588a9106a211c07680ef0182028c81293b102d1456618d8653063d366e43993d504ba366c0ce9158aab701b40a7546b8146058ca3547e3873e098c89087e2a4630ee4918538585ca4e129eac87327aa205219bc23b066d55667cb9156aaaf1f2c1995555863a0e4c0ce823904bd4dae08f90fd06460ba49b55551872608e4aa8555396b2365411d80cf066e3602aa8c337181d553e18e864f289d552e05686df04c155064238154aa3301e45db550fa84a0e4a37ac5c90dea1faaa71c6bf0dae1fac2e48c58a98f0f6c780524fa6760f120e4c1cb0392493aa5fc3db1cbd51b60328148a83b01e40ad53d585b2531c12e527780ba0212869c5e5030142a603c81549fb30b64172889b0752332a7d8c2e52a3138060998fb2923301ec5fe46f78d161d02263c5e5028a060219bc71924ed09be39394e280fb01f448c826f0b9a131c3f586fd0dda0cdc1df924921524e6a19bc07d0b9a131c3f586ed0dee1bf435f826f03520cdc1b38fd926760f3445288ab115221ec49b8847103e3ec42f394f107823f447f890d306420e4c083811b022a09ac13890ed279208c434187411c01461609281569c0331d47008cf89fb301f426389190b9a1fac37b826f066e0d9c37686fd1496291c6238d31199650747d894f11fb2434e2f381a905d20b9c184862d02d2550c05b80b104ee08c49e4801e9fb30ea435f81a906420e4c083811b022a09ac13890ed279208c43418741126224d443d8847103e38060ad81570fa20cb4a5f8e009f6324640c5433780fa))))) (q (q (q (ReplayFast.packedGroup 6 0x344704cfdf2569371e0a0813b003d36fe370806b0565366699f8177254921961c882e929864e343164857a6a23d5a41bc20928b91d1e01d803d06451b8615c82b30cf246822cec5c320d5155e3c38c14862b546421594f6860f026c432415f80f22da2087c59d00fa057c37085cd0316179c1e087fb05a6043c172836707260c1c9d78169062e1fac35a824f001a026c3ac84c7204a21742c2917f0ff244648cb874708ea53dc6ec430782be1b840c583c1021e0b941c9859d06ce01f43fd82d30bce17340519175227a1fac3fc879d0f360d243e2860d204a09662c280c11f16072e7ed83cc821f057c370818b07821fec2f385570b9a01f42ce810f074a0f3445288ab10f624dc0e58169020e0c5c18487eb07261afc11c86b5049e003404d809f204a16b409290710ad21fe4387829504b20394974873d184109661e695411151072e2ce815f0dc2062c1e0807d021e0f3445589370aae0e941b994f10ff60b4c2e680a3039601cc12c87eb0d7e45d4974839318420c1c6df4259839601cc2ce815f0dc2062c1e0807d021e0f34454881f06e653c43fd82d30bce1df418a830b04620e4c341913d0ff21eac3e641cb81461b840c5810f079a22a442388ab106a544a087c59d0dc2057c1b9818b29e201f41e08ff10ff60b4c2e685e71fa2155c5fa8ccb04760ea412c87eb021e01cca2181cb02d20c4c184823107261a74aa186b5049e1c1c006809b013e40949a7907083971b84087944300e6057c2e6807d0b3a062c2f383c11fe21fec16994f10aae2fd411d8ccb075209643f586bf1a620dcc7e880a322ea0e4c174830704621a0c34e95430c5a1ac435987f90b5a1f242b490250e82030441b893a821f057c2e6807d0b3a1b840c585e707821fec16994f10aae2fd411d8ccb075209643f586bf1a62043c0b481070612056c1c988490d6a24dc127800d0136027c81285ad20e215a481087f8821f057c2e6807d0b3a1b840c585e707821fec16994f10aae2fd411d8ccb075209643f58d3106e6028c0b1917507260b640e587f9021e1eac69293e51a5604cca6e815883971afc38780ef1c3e1cf2087c0a30d7e332c5248a4517ea07d41e085e70ff21eac42b83a90476039c4178831106621ec4398847103e0a3ca5e826102b63e4c3e787d10396043c31992e125a909666658bf50b9a1df418a87950fca0c5c18581690726025c89e824f0ff2186c35d87ab0f9216b43e785550ad225147928edb1b5a36ac7548e8304b2508242ecdd11c66039470345578dc2062c0af85cd0b3a311c2f383c10aae0f341b38b7500f221722abc15f0dc2062c3fd8c7500fa0b4c5e38c47072e17342ce8c372676493ca7888a5114e22ac4488873126e0dcc6cc8dc70aae1e749d7811f0fd6538c9f2826318de0e243da94a29b8f01cc2e680a302d20c5c18994e31b7f08c44f6c6830e81155e0af8d9900e61674370837300fa2f1c6238397249e22ac49b8835114e21cc45288db031653c44f487fb18ea0b4c2f389ed0b9a36fc62c917b1b8e02cc24481691c120c5c184949d0aae186c9a74dc798d230dc4f689e918c603ac0609025024a4b1c63787b51f9536fe36b82610e82067494f4d9980fa2f1c3708c47072e493c0af818b0782179c2e6885d9152211c455883502b6041c0ac8169024a5452370c3d90b39057e2ce807d0dc2060c0af83671b32308c63b8d33176e0e941cb8079078a22ac4548835108e21726ccc07d0dc2060c2ce815f06ce0b441dc82e505e610ac04594f71bb2131c3e293dd279d217e05193ae82bf01f4370818302be308c699839726760f1445588a9106a211c42f8d4f00f620fca89485f8b3a01f46118c77047634cc1cb933b078a229c4398d97115620d41b994f10782217c0398d9905a6089c3b287510eba3604a1380d31b434e9c6b64d99aa3a202a6cbc19d0626536c12e485f80fa34cc6118397078a22a442388ab106a31dc42ec83f2a36039a41fc07d1846536c0d2c10702b5057e2ce86e103060dcc0fa807d05e610ac71c950104760e7c6cc933b078a50ec45288a7115221cc7cf881f02be0b4c39b883f00f601dc66a950914c2297c9d780a3253a097436486db034a216c42e89170ea24ecc69f87ab01a64a5497681cb0f9a1dfc407483faa020e7c9d883c482bf3f640c1823b26760e7c9b187d506e607d4a7882f31b2e01ec03b8cd52a12298452f932b275e047c051929d04ba1b2436d81a510be218c41f8da10226057c170889a9b2f4cec3ea94f10782179c6e38d9711360b646df8cdd2656510467784f51bb344dc6e94dbf86520c9c6ec8dbf0fda05dca9e4fd99cba046c01981689b331b840c1807d0b3a0bcc2158e392a020e7c11d87d529e2332ca2183a912a6344c8bd8e5d1fb20b4c3b28d1d275a20bc4198d991b96226c423832702b13f6637081830b3a0bcc215807d1c72540411d944312a6344c8bd8e5d0b960e7c3ea83c10bce365c6e991370b1213d468e9441275a3f644174e5da792021a6d0ce5d1b42072c44d82e30c1d38e65e38c47073e50ec9ea4d9b8eb218240b446e1a29a16766cd807d0b3a1fec1698e390dc20b944908f6b2a4d3e2ea948d309ed70f040a28f8a8dc338e42ce83c11fe2366c03e87fb05a6179c2e694f125363dac3f586bf1fc60e5c99d933d114a229c4558da71b524a244488873106a) (q (ReplayFast.packedGroup 6 0xd941b38315024224641b283670316043c179880b0e5e4ecc1a387c5056e03046cb842b1a660f3445588a9106a211c41f80e69b2f022c6ec49198242043c03e909503160ef41b98dbb1232308c67d8d3307460e5c99e88a5114e22ac4488873106a202c3978dcf1b420e4c11c82a91b2e54726e7d3b30f56500a48ccdbb024242541b9810f03160ef403e82f310161cbc7f885e7286210aca2183cd114e3e7c48c93872906559403d95091a724ebc08f917b01664cdc00f84f90b5a041425392c7226e40b26ddd0950316043c405872f27661eac6dd8cfb1a663e3c45288ab1152224441a8847107e50140734dbba12a062c087880b0e5e4ecc2f383bd1fe2048403e82f308563a341e688a711563e7c41a9251270e5594a418fd91bae45fc937917b234a40946dd84330996373a937c4e31ba145fe6ab8dd922fe158c6e95251879a22ac41a807d27d24f149d74e8d83160dcc39794310e6e062c9d987ab0bce0ef47f88bf514963a341cf85cb22f621f47ec8d25275e047c0599337003e13e42d6810509464b1c89b8deea49f4b1c8bf51a581821004073811527fd45fe1de85e50302036406b917b1d0a007c08a928ea12b0f64090504d8bb60344a254ffd826604b45a84fdf820e05a27b5c6230c361f226ccc57d09ea057e1fd902c8243043c03e812102be0b941db818b1ed60e4c405884f1e02366483685849fb7062c1728f6b021e0bcc397820b1b32161c68394430116541c5cc4f8b82824942704c17f1d0927164e28d1c82bf057c090880a90bf192c382415f82be0484087807d10be0e447048c2319f634cc1d1818b267a22ac41a8da11d1f1cbc15c4da180fa308c08780c102fe3a146d04e0990be0e440af8121021e0bcc0c5872f0bce082c70482b89d1b34749fe901a9c13043c7048e8585ce066c247917b2aca1002704c4e31dfd226644c8950938b4ff468949278cfa1f2242fc15f0242043c03e885f15462a9c6118cfb1a660e8c1cb818b267a0e4c45388a9047221cc423946b1c0a536c083811b022a100471880e502b5217e0af8121021e1cbc7f883930492062c2f3885f063e046c08a81651fa2100400f902510e301ac15b485f821e1cbc9d985e7072609247f882f3041601f43b7885f0c2e18448ac87c90236045496384010301217e3b785e70f42171c8368fd91fa24204aa1867d04691576366811b022a100495f82b703ce007a0afc121234a043a090c10f03060ec409082e50aba0e4c0af884f8fda3f6a0afc2e5072609245ac85571b0203740af455d821e0ec409082e5230601f42ae90fd063e0c7408d8115032a200c1c98249109e007c0f1926f0aad213e30b89c7153e2a2438286d50f0e3cb22aec12105ca043c1d88fdf0efa0484172810f0762060c03e8803072608e42ae86290c2e271c54f87a110be44822aec2e50726092411c86cd0aae037415b81d720da3acc42789530aba45ec6b584e70daa3c6a427cad502be303a366c199032e0ad22aed43520d5155e0f1925100ca0ada090c12119f6060c5ac812d1cfe360449c815f81a238c2090c18300fa200c493812102be1fb47c58cf916ae35fc09680d11c6224e473f415f924e043c1d88ff102be171c9d7811f21fa1d1ca38933682bf043c1d889270306057c1c882b9056a019c81d855719de1e1c78445579e1239fc3c3812d1695057e0c1810f0762200c4938121073e21c44274121821e0ec47f8818300fa271c0af81210e1e1cc439986cd26d6155a090cbe515aa04b44e38ff10aba30549d790fd02424cda2aec7871d223d4c0a685630aba1fe2493c10f0762200c7f8818300fa1df4493870f0e621fcc39986cd138a171c3cf879728f527161cf8eb328ea213e67c8b571b1235fc8c8884f25691b36087828500fa27144e08ad517ca308460783ab209a04b495a80d102be214442a885303ea3e7c410889509a613542c784830fbe1f6c1bc86cd065e0ccc33485230f5e45ca493c10f0762200c0c18e09124e0e4415c82b500ce3a1487793ae9d0b043c03e8eb31d0a178c84d87ab073e21f4a3a8d88924f38241cf877d021e0ec44018ff10faa060c142807d23060e4c11c824922fe3ff4382924f275e1e5c051912115322a745ab8a9b02ba19640ed82b7018224e467c83ab025a05bc7478e8d10a21c8436486db102a42544935121873e1b5448e91210fb9493e3d08e850ede465e2f187f89ffb185c7fe4e85829a465c5878cf919e61b540978e84a32f1614a3a8b57025a3a2a8bfc95320da3acc78286d519f22d5c5da8d6b025a01e48bd9450a2eb3c14750825b1c0941b69d7811f2ac5382608783b1030601f456a8be5025a0eac70482d907220ae415a80c1038a05bc911832e9c1301f408783b103062b545f2906d02be271c7f883931c1209247fe506d875604b43cb876f182a1fe482685e318361ed4a6c4ffda4ca4564329811520da007a704c07d03062f940af810f0762460c56a89c71fe21e8431693af03b6028c15b80c11c12303a0afcad517ca04b40af8ffca21b0ae498382b4a0e307f46e6506d83b24f6415b506b863645640df487580ba43ba438c6d5073e555443888751f2e257c3f085b928353ff66e690931cfd3f8e0ed82b69fbf1fb41c98fdb85560d6a7e5c2a922193e2e36a8f051e123c2c7fe87cb0c863c0a71cc4f50afa170c1fd85349c3f) (ReplayFast.packedGroup 6 0x53a294fc7830f1a183a94ec78f06010a5e3be8296a5371c64269529589de143a937c00301bd494606084c78772131a7fac1d71c360adc427c391109d148e02d8ff50a45493e452933ca34b469470d523da0ee3e6c453858b24f5488e0b8812525324cfc3f693faa3a70eac4488f97065e05bc0e280c1056546961c8933ea28b13e427b82f0a26f0e8c99e4307855a0c1a86bcf091f6e3c1215dc037057540c60e2832ea05b01cc0744fd9909622327dbc64b20613eae1a582b29c13090c7f78dcf84fa00f44b2c649038124164328f0285ff07f47814297833a0bfa149c29707060a4a432c6450d4618743d1478189b652623a3c15f0b5642e2357d2cd1fc10c3e1d5937e861318443d14259847209fa107c04523a5048609b85d90666488c0b9410f8146130203ec007001e0212010c121021e40b42e6818b077a3fc47db802105ca0d9c918933f072649940bd813b04921d1a010cfb70242043c816818b077a3fc42e691a504b21fac010807d02d24ebc08d81151fb20c3c1c882e90612179c7e8820f0fda0d0c37d864309ce3d2c108cf490f963d0a107d025077a515c15e93b3029e084410784330ac61aba3afce0d1bbe039471f47479fa2007a187c10f024240b40c583bd1fe2173403e8169022a046c7ec93af004209643f591a51f6e0e4c12485e7204a3f44963955b0b0a4c643a38227061e3f6a3a3c31d043a1abe18784771b9d0c3e274875f08e901f601081210b9a09643f591a51f6e043c816818b077a3fc403e81630bce3f4410a82e905ce0c3c15387ed0686409437d864309ce3764462814f22aa18fe7bd8f7d0f963dd2187c07d021e04842e6902d03163edc12c91a50042058c10a839105ce0ba405187eb0d7e0ef47f893b3061e030406b8e091fb2451435784e70e8e03ac1138831106a20e446688ab127a0f346988d1d1a261d0492d868b0b6e341ca0b8d24861f4a5c15e8205064508569898320804304842e6902d234a3edc087818b077a3fc40108169275e041c08d81151fb2179c7e882152866007c1848dbb29e9085681281252862050c3f68585042a0f343c088a8842b332c69587b51e5506be70295311c61008609085cd04b21fac03e902d234a3edc087818b077a3fc40b185e71fa20c3c17480210fda0d0c37d864309ce435a010c39103ea4cdc15a8021035e45ec3a38033007e08542738f191e3e39846e88f0f012210f431f430f8b9a179c7e881630fd60ef47f8839324a20c8418f824922f61bec25984a9249e087c11085ad061e1fb41a190f10b0a3c5a187d3b30eea1f24a1191371e2d09668d28fb70242043c816818b077a3fc42e6807d0f2a1e6c2f38fd104b20c3c0b483170622046c08a92c121024154aa294328abb4f24119430f877a3fc43ca879b0b9a179c7e883430f3a07d4187855c86871cc41a1430f861e0c2c173839103ea0a1417988651c120a847ec914509ce008401f8ddf1dbe3ccc7a380910cca01340e886411f5521961de94572766179c7e89025057a25942198211120a007c8bd803f09ce11bc6e7455d8bce3f441de839321024154124829d0536550c9d990250f8219ec2c285310aba128c2538f791dde3db47b08e491eea10dc4aa455d9bb248f405f425982421734816818b0bce3f443f2879b0f2a1e7408783bd1fe2219484082590e6615749ff48658f360c2c43294f484b304842e6902d0316179c7e88fb7021e0ef4840873303b6550c9d982b70f820962928c16307260c8412481af017d3ede090810f205a062c1de8ff10b9a3edc17285e71fa23f1c3f5925102d2046c08a8fd9286605048124fc78b9a179c7e883bd05ca460c7f8879b256e4eac39993b29f6f40b403e91a505ae0484087818b077a3fc42e68fb702d2046c08a8fd906e640947028e31239654c27dbc5cd1f6e1fac1b98fc69f6f0b5c0c583bd1fe217343f283730bce3f4493781691f6e0c446109183299149be2e685e71fa20b5c1de8ff11d1a5314a7a525182c650fa4a4c3cd0f56252445451a58ff604828bfc39704c5425635f8260a05b1ffc0904fdfaa9e1faa7edce491c2a03946f74fd982fe3f442004fc782c64be41914fb782d24b048ba4e8d82c6558a6ecc00d000602fa6e7c5891e8124663ce85c50fd520fe21a91fe837318743514121821e01f4090883f05ca0edc6e789191bb206e2105d3b3069240920dcc10f107e0b941db8dcf0416460c5538aa302423e2c82a83930e920d6c124813b03721b1a105c10f107e0edc172812100fa373c48c820b1bb30d9c16b85e70e5e0e4c9d9829b069206026ebc5a70301082e08789190242375c48c8121107e0b9403e82f305ae41b43b28fdb04160f3404588a71f3e45a47db4dcf9232062a41fc121021e24646e7883f1bae546241fcd3300fa308c1cb8cfb07460f144548847115620d441f80ee9b9f24640908dcf1bb2202a742c58d0a99376608782f3058e082ca7b4dcf821e24640908dcf1baf0b1c4054dcf821e24640c583bd024201f417982d706e637642f3820b0eca1d8c04592511bc64e1c742917b1b9e375c0c04e859f8e1a3c69c4dd986e601f416b82f31732082c3b1808b1a0e1a3c6f14dcf877a0a6c6e74dd7a396377a6e7ce85072536ee12480b3203d368612a87dc9b2f028c7ef491987b60482215c6490c8a0c8a18ac2390579048617981211232))) (q (ReplayFast.packedGroup 6 0x42d2477c1fb009a23baaf4c0610109480602092008a47063c29141d5831e1dac196860f237607528c7c635087a463aaf3c6010b11579684282569d8f3b1c33550758cc2013483a8914a5bf008c31892deabc7016c47755e1801a1232aefc6511f4957763699028abb719b433c8230abb30c3402a48ef8cc223baaebc3a7072a0b6c1e2953b11493eae1c88faaabab033c1324337874e175485740d581aa0cdaae9c39f0daa40a2132c5d50b6a099275bc3b71d6d55c60689570aba304b43f190b6a1cb121c261466b8cd64392ae7c663101d573617d8e66834f00c40d355cb833e3a82ae4c5ab0b4a14d260bcc170dbe3582ae3c06103dd20762d885d1103a3f329a9c3950daa4d4aae2c12d2b870eac85855c18b8205a27d2c5bd0af63e928cad2d1232a1c0aadfd0cd29d912463c385bb0faa13bc2e8926b11fa23fc3b48f9f0a1a1f7c3ed837d092220ea916c3990daa48b499e55bd8e7a24dc48155bbaabe22b2adcc671226947f637591fcab6f1bec3cc87eaab6b0e541e455b38ba217ba929d08d0f22494a96dc06725b5515e1de9456a71b092c9c6534f8b9a4d3a8f9c6cd23e549ce1cd9272a05316d481455b19e46374c0fd8edaa33719148cd55af873e1f7aad6cdd103ee3b629e9c3a7265d4bee035910a9e7f0ba43cb877a9de3033c97d4ddd89724f4a408c8110add07f60fe81f71de1376e6ed84371bb93cde79b84391e7d566e7b28de99bd2566c6f95587ab0e14f2ad5c5ab0b4a14e2ad4c5f3215742ac1e655a7802a001c05f55a585d243c2acfc1952b3d568e2e687eaab4311cc1f283fd0c5956661c882e5283d046600382e7023241aa845c4f921153dc621e8f609ecb56647b284391ee1567e0cc827cab3b56646f4959b886e37b2accc43b087a3d7aab5c5b30b62343a981d497295255aa801cec920064c0aacbc5cd07260c2c3f555958d2a40f2ac9c6450c920c72ac8c647210d563e2da85b11a513b861968ee091a32344456558da56e1faaac5cea91db607dc6e9553385ce0ba4a995589a9520c7c18e8195292d12f62e584bcab0b0654ac2558788260c8aaacd55911f9458e17283bb06b1422e173908a9b73193c6dc48278baa209c0b845258a4a458aaa2c4fb0f7615caa52d4a51e895506aa29540ab0b065c11655839eda3dd421d8deeab030eec3fc53d38c9a4f4aa45c2e706410d6e1dd87bd06b542c62ea882702e53b8e1d3948a9d6f1b1c3fc4e9d85ca42c26e4ceb71d3a07e40fe8dc89d3b370c0fd8e9c9d6f3adc77181f71bc555fe32887a0aa4b3b54a928dcca9cb3e5ca72557d8b6a16cc59e557b872e0e644e555798b6a16cc68b55779f2e42daa23cff1288e0e4aabac61d0c221e82ab9c1c71dbd48ce1cc92329fbb4cac1cc8fdcaae317541d38264aadf188c9de93f2aadb02b49564d638b6a16cc2d88d62aad705a400f85a30209456618f876f11d7456447555699d06374c0a98e62aabf239c2f9555b928a236c2a4444180f61102aa9d47d079955462e88548aa9f39046f080e51c1d55265df839f18954f4600693d0aa8b2e6c1cf8b62aa832e548c88b9aaa770eb40ae953a9d0b3a14458551daa3a06023d4c06b0ae106f68e281bd0f521302a9ec12f0fc64cba143c287102954ee7cb8891113605bc143832ea8b31df4a2c553187260ce41595455a4fa0e4a7fecffd28a954b63459098a8f30eaca3c54dd87323e6a9ead4dd27aa32f2a6ec78929b9541e1b4836b05e1506ea0d95070c59548e32781c2aa3b54141c9551b872a3e6aa8cc643045d54560d59522aa270d241b75505869e5412357c3a30d5d3f9e02e8fe6a4df00149375509800a000c06e53cd9fa24f342d65507a1d6006406d550581fe54063bb82f082430eac09054ff833e2e628e9c12d23a54d0e2e380b7268553de035903a9be307e46f854ef89ce377aa74c0cf2665538e2f29150a9bb1e1c65a54db9f2e4cbaa6cc6b5277950b6051942ca8df1b54a3754cb872a0c0211ec23d014a098aa64c6d51f7553161e1818aa973010413d54a3820e067417e549d82ee15ca8b9c395072e2f5a0e7c18f22e6073aa4cc27705a5523e1cc87e0a90f05141b154838f561f3aa3dc1111f9951e6429889528b551de11d839b102951d62dd88b0a8e30e74a37c7890fb951ae37c9392a8b70b6ca774fd99fb20c02a2cc107060151464288887060146ae00291aaa88702dc0b4543b84ea08ca17bcf9f0fba097e439881505ee097a965d32325960cd2a1ac2db07464c8c9658330a78b06ac9e25433890e4feaa13c1ad05054fee2e184c527f6130aa11c1ad045d508613d86b10c9e1c0aa0dc0170022036a38bc7170d0a1cfaa0bc7b50f9d503e04e848ca80b1bb437e86c69b3b0e2416c8d9d051d500e00a800f01bd248e8dd8922a7ff4b2497b53fb87f613a29f4c78f1f994f7630987a2a7b3170c2d684a70a794f563c78d8aa79f1afc1415089875242223b9c7730f454f1605d827aa7631de427e82f086b70bb41ad53a788d208d29bfc2bf03ae4dc61db8ff8a59f0b6c967536b86de08ba177c2ef07254d8e3c885b9022248929adc39d25014cde0ca8197045d4c4e0d580bb05054c1e06f81809fc31ed47f052ed89ae29ea291c3df0a454b8609781569dbb01cc0ce8edca49f3e5c92742bb845e0aec11a52d581a2455a966c6bf25831df43f552bf8776) (q (ReplayFast.packedGroup 6 0x23f447f8f971f3e002c4e7896d137e46441bb93bb1375002e2fe85cf07ca17cc47f8f9f11fa3e5c31286170e0a002c00c8a6b134a187c05f8e0b14e1269653e85e3134929aeaf7839f23222a2a1f4c7872b5d0f961f285fd0b9e467c0f784e687cb1ffc74781830b8e17f42e786250c2e0fa41f28705098a058c535877d27be4b0c2f988fd11fe3e5c7cf89a50b6a4e243ef896d13760ddc95749a5934a2a0c96a8a96a7bf467c2fe84e8a713171c1f483e507d616d41cf95af0fc21df435f93a30a794c5e1ed925d87b23c0a929c3db07b208da555caab1d41467e74783e9233e0f9425e86250c2e1ffc382519f8c4a185c74787070ffe187c79bc3db1e353a3e2fe81ef0b9d389606980d112e137a6ad680909bc716e4277811124a52aae76a81f91e05007600e8a5d8bfa173a515c12302d126e67a18f33086e3cea4c0c0cf1c3900760f7801c8c530e9c99e401d803a297230fc9b91556273c36b8a70803b378c2fe8981003a16242fe85c71fa2178c2c3401d9d1e0ed479b861f0726389400c86251456093c0c182ab0bfa26041f3801d00260fac2c285e30fda15e40a4836906c1187e4c08e8f1456002c00c80bf1e6e189430f801d002618a4a838de90b8e15f49d7954d1fa2052c17887f725321cd26f4ce8f1e6e37a4312861f058a1cd26f4c5fd076a2604312861f07ce004c1f580190b0a178c0c187ed01ba15e439a8fab207528ae2fe8a5d1bd228ac712c5c70fe63f42515ce250c4a17f44c086170b0a178c51589810bfa189430f8735058216142f1919e93e727cc4d24a5d8bfa29728cfc3eb29263fba79bc61f0c2e0f9c009800b07ca3cda86ec7ff0e0542b62f4880a9feb56f42f94f378d464f7a796c377250126064c08e8f8bfa37a62738de38fe629f24f9ca97273a27ca52ec7f31e5928aeb048702930317f4312861f0c2e0f9c1f28735130211c423786a3042e08a41158a2b1bc629662f38f2c945707d41df8de907ce00740098019030603747fa87ed02923a3a4c0c5fd0b9e37a43878a5d0ba617cc47e90170fe63cdc515818314fa260452c8f6781a2480a79bc5fd0fe60f0c796d60910153a3e7be8f6d1dde241c74a4e2587d20f942e580bd097d378e2fe818a9bb70b0486e4aa787324a0254fc39526452a6e2da95c494eb10ec6f34a578bda233c4814a39825e42c20f7c7fb03de295c2e5954d147216d44d28a83074e4aba52bca9b147328e40f78a572a9a171c5418a752bee4caa52bc1ef131217541d38a830bde0e648564a3f877e3a3a51cc5d303de28c685585f093f749741e449d98e1e134a4dbd19f11fd26aeafb88b083df200c89189fb0bd2187c009800b003255344db8803147226ac7b385cb1462037c4ec81ef204a034c0b391cb10ba4c5c23384e29463200caa685cd14ae171c51f8a390ba616bc2f3872f213617ac3d58901103e49624dbc8032a9a28e42e989fb135616bc2f688ff1206233441a8a390b9617345188a57291226dc161940913b127ee4018a390ba617a40c5954d0b5e059c2e585cd0b8e17b45188a57147e23fc3c38f9f27fa432445889b70d7e53844fd4a9b8b6a16cc5384a918ba617544c44a8981a6480a53ec5cb1fa129ae1f283eb1497170c29e4a09875a53a24f0c1752776265e06789e08b9f173c3fd89971411271e6ed8f371bc5265e4e3899714962a9c2e78a8907d20f9453e85af0b7629ac37c942894fb1e241cc88b1244a258c1c0890a938f265c52589c7154e062c9c38a6b0b9655324cbc8030b9f265c52594e50b9d265e50489970ffe271c1798a9f0c4a185c314880b0f461c1455386d50f120f6c7964997a712265c1e68a4a932f1ffc50482f30c4a185c314880b0f462a9c3c489970e062a6c2738f7e932f004c00c848f288a55940c185e301ba265c53e8a91221603440978e24a71328241f483e5114a229c7cb8f9f0b9e292c3ff8aa70f1222c486085af0d7e50a454d45cf8786202cb0485cf0bce265c9c48a7cac173ee496c53c7a4321f4a544ca09020e185c31483e507d60bcc0888a890b8e14f43d196090ffe4f1a798c3992921376e6ed843b087a3cc2090c2db0f6a0482b04c5cd1fa1581e1728365063d58161cc9322ac0320d40745429817a13128f8c12502a650a27b3cf6702ce58027b3c5c70b9a172c51885fd149628e42e98a57147e17f452586170c520f943d0878724d63d9c47f849323e158062e685c714ae28fc30b86290f421e1c70c55fd872e5242afdc2c11fdd29b6302846e939317742b749b9937229b436f89c893731b4c36a89b89d073a0c78a559d8bba15c286ec3b121b93d961dd8ff49bd357ec1f283e71bd23d94b00876107ca0f9c6f495fd1ec937a6b00959d0ec237a2b01c5e30b5937a61f383e51bd12a6e312861f0c2e18a454d8a6b0da62a9aacec3e507ce10d430f86172b3a1a846f956019bde0f9c1f28f6108723db2affc7cb0e7557f621a861f0c2e1a826f5c43d1bd548fe172923eabf710d4009800b010d57561d695d4abeb0b0c7f745fd8bfa57d2afcc8ff0be557deaaf89609413008450455f58bbe3f428b5c50b07f1453e019914e9d073cac2a38e82867f0cfc8b555f38d621ad415c55f18c22186c38355ef873e1b542da87e0abdb192c3f29116abd757ac5da868b173d57ae346868f1a99243e33d890e88cb119404550b5806e) (ReplayFast.packedGroup 6 0x5ea23944928ee036c00b8a93023e284c4d989bd233e1ff44e54a13a8fe047c54981070332284c1d19137114a22a47cb884722fa0efc3fe921913164e444f1521987463f740ab812d1341284e4bb83a7267a22947cb8a1295272aa4510d47f0315005e00b898f955251fc3fe818a80371f3c90c83cc802f036ca24801b144a272c89b88a9103e51dc96b8aa9032e0024008819b032a005c9d78321017e1df43e787d30f6a1a0c549823109ea51fc043815f0b02062a00dc0db073251dca24819b032a006c4d983cd114e3e7c190877d29da1f742da8a211002008200dd47725ae036c1cc93231152207c4538f9f114a3e5ca3b8197001200440cd819506421df4a7687cf0fa6162c2da87b50d0642dc0108231030a021c4c7858100354b5e30c862b033606543d0832086ab11c4115846e803716f40cb81990022006c0cd81950bba13d41aa92c281b751dca2480da86ab4b5c1fa857106aa0e4a06dcaa9141e00240cc80110036005ca3f814912f604b481983bf01b62752a3fc19903360f041c95477a892511c554836ea8c316d41e7544987763fc2a23d585266e00240088087285711b478054298ac6161aa08c74b2765502e2e68168a7e3502c1e449819e1639fc1968ed481b7036c4c04aa987a63fc24fac78913e925ce3c4897293fb1e244fe4a21944a1b5451041f79d4237340fb8ed49417282c3c48aa887670ecc7f8499993064a044cc53df8e06567a9edc0d101d54c5e0998faea49f0b6c9b14fc59f8a42328fcd24f2775284e9dd8a129f8b258c45795b49dc722942c58fc49cf73b8c1e64e6d876e090c15c839305d60bb40f780b1016e007a710c72f0ff1379e0eb907a88bb139c274845d09892a5e1d8875304864fc454b827d036e4f6a54bd3f10762090c9f993170ea609e419187e50c962a44a148a9701761e846f3875b221a18dc0bf85251e81379e1d8931727e209e419187e504864fcc3258fbf282217a454894290ea62a5c05d8e210f42140c01f93df04a21c0c30d86b32b3207d49a691f9086a43bc0bb817f09ce149473d8091213239b40a98de69cf739ec84c8e92a85309e4191864b0fca1ac43a280bd0e052a4615c8a9105654f6e01e93daa8232014010540581da4aac2f853f18762090c13d8fd71f864fc43708fef0c9e4c5ca0293b70c36200c3ff94450e055016121827b1fde193c71d861ea7e3090c13d8fef0c9e38ec9efc49d00ce187a98bc2430762058ca408392a0e34c5c8388ea0a7b738ec54b46cd85721b3420052eba5d605ca9d5cf9725a94e6e3809392a7131f542dc8828a70303440b852c7874e4bac77851fd8bae106426a4f67849647f267ec79d2892246219bc5b3066d3336276853c97cf2f9c6668cfd2b5233e267ecf670ffa33f27b3cbe7199a0e640c28b11074e4b1a678cf99117d2f9e0c18b11031233e47b38be7268a30e42ea83d907b60f4c3ff8cfd0b6a0e7c2f788fd11fe3e5c7cf92612b5e22c48c88cdf0efa3214678917b25ea047c9d790fd07222a5c3f993d919d213d4068915719e93d9e0c18b11031233e42ea83db07a61ffc67e85b50bde23f447f8f97202e3e7c77888b1187232147b38cf123220ddc9578ce89ecf090c87d875326ea4ebc66f8a970e1e3d9c674534fa55603b29a2c5d5260740d477853018f1e144297ac015001e43b2971c7c10f7618b2969c5d51de148be1cc922ea58f4b64452938119d14aa62e6811d255107be12182b31fde07bc13d44438a8e110a95bd42b01dd1f8e1d387e302e501363c495be804f009c0fb804d25ea074a926c66f0eee18b26dcd1c51b721302925c069085947ce2608dff012109961328377205147961ff80b9097d467e1cc93da87eb17741fa51398c6a196c39c849323c9194601f8ddd082a19443f546378d660264246400b801618da75bc00b1d6d43b60059588a1c3002c9f850b380165632840c00b2951413e0059302a067002ca234fd18016525a747c00b2809371e0058dc68687002c1a14e2d801638b2200c00b080138ee005947e9c4b002c9cd4e0b801642026a3c00b28c11b1e00586c6993f002c9264c9b801650425ecc00b27552a5e00591f29523002c9714a8b8016492a541c00b269d1ca6005872894fb002c9634a7180164b4a535c00b256d2976005903294b3002c87649f3801643824f2c00b216518b6005862c803f002c00f49e187be573a4e8c3a510fe52b2102c20523a9273e2959078937f1c3488a8536937726ec4df8bd10da62f624dfc6df0daa329a4ddcca917b61b5c65f499d8c8626724d2c673042e4d124cec7550e09265e043803502d12626a3b88a692e300e486145fd9a8e326c64f45cf82d214dc29c803f0ca2129c20843eb801609fc13e8095209d0f9e1da919683df002c32792e2803b001c89c401980160d6c1a1400b94ba002c2f4818b0b9e07bc0058a5880274cb4178400b87ce060c2fe85cf0b6a16bc005801d0026006406e849d1fa2178c2f988fd1f2e1ffc4f943e783063a3c00585fd0b9e0074009801901ba2a4424e899707ce26744b889890e320f6c71d43e78be223f47cb83e707d6278441383ad075604944e8915713ca178c98049979c4a265c4c4496d8d7e4ae21f2c3af07c918961b2907a8c3f0ec41608ff88c2f57dcaf743e586ca47ea005c7ff0bfa173c0f783db03060f942fe85cf0be6)))) (q (q (ReplayFast.packedGroup 6 0x253a0f4c7970f3e1df49d781e929062a4e9d98343227907a63cb879f0efa4ebc04b85c707720b9405b93e121c2422c00f81e91517520c1b14a79830a29e40104a838efa1f4a53cd5a914f129f61a182b694f30b9408f93af14ba29ac0c18b9b00f229e40928159109220d4541898f016602c453e4a83816e02e453ecbf9266a345a53cc18305ca047c9d78a5d14d606146998b9b00f2028c1dc85e70be6060448180c12c0129769d782e506ce49949c2809714ba263c8454a718be64aac36e4a6b92321e74a1f4a5d85ca0d9c9329231003d0126172923906420d9c0244a5384860bac13e95f5007a007a527c5c7033614f2523c345068e4a9a51ac0d1206a05c2294c49f0a5241e2512c6bf0926568c8a4852d1e6928863758196941f0afc70d419580620652505c93710de20d434680790dba484412d8202861b0afc186820e93fb3af48a349f5804232724f7c04112c927a616d925e93cb090c15e49e3871a3fca310c6d30c41277630084672851276e32586b3032d0026004958c93ab002497149c3801239b21f5c00907d500660048018921f0024487400b8012002a4d8c0091d6d26be00490b2935b0024ad049a78012413a4d0c009279926660048fd093270024747498f8012371a1a1c0090685262e0048e2c8803002420046c780121b1a4c3c009193d260e004947292f70024545472980122a0a316c0090e51189e0048a7c8c33002453843b3801229aa0cdc00914b9066600489e4832f0024316401f8012007a0cad31b0c82477200bc0572301004623e93f480130024008801703ea02145498195032e066c6ea88012a0d005e0cd819503320ecc00b827b2b3e189c4c786190eaa4cdc1ec8a208c4f263c31349678bba40aa313c80103360ecc00b89670c33066c3138619017a4f7a4b3c19b0766005c0cc819504f522b6280949287670ecc4d38967131e06144d789b1079a22b4473946113590ece1d98967931e26c44b38aa9134e0e9c1cc83cb114a3e5c9dd89ac92ef33c483b462b8daa18aa4b7d0b71f323e3a315c5b51f4518862dd922e859f1754ae9419b859e0efc31086190c56066c70543a181a2176c73d42cf8742512416789c3131e25bc1ed89d528fe263c4e182cf28920e844b783db0c4e188430c862b2836293c31386210e6a28d4302910692df06144bb896f13de268451280cf12e73e3c0968a0492df06144bb83c307320f2c45288a71f2e3e7c4b7858b0b7616e44b9897b26ea262c96389e292f70e644cc898329b925ce31586190c4e1884a0d87a306de25cc72187dd13061afc05e961692e725cc85b89f492df0e641e588a71f3e48bc91986bf0efa585c0b180bd288e282c94089fc874351fc8cc43378cc2009a167d47f13860b341678337134e275431386210c3218aca0d897b019e0e840e39449141d0e860cb87651c5d0cde4c789c328fe27a44008ff107420e641e588ad11ce22947cb947f13ba264ca30898713b60cdc4b74987a5a6261a4f4c9ef1342033c73d85d510022a8a4eec0bd0df2585a4e1c3db28fe263c4e189dd12f6294c4ea92d31f2e23f4a308a3493bb263ca3f89c32af627744f789e9134127764c7957b28fe270c2da8a790baa55c496389dc93870b4c52386270c42186431588011385291e169947f131e20045518a47073e264a53cc98f12f626844b79077115a239c1e182d3131e55ec4c394611002264a4f4c5d5258d264e4f4899314f2176c9635621874a587e3c49232ac3b176cb0dc0d129b9586606095529ff70e647dd90c107023feab0bc199032a0a02b0ac4f50af615cab09c25b0e7958460d6911c902314fc408560f8b921faab06c235006e08ba1a8c35106960e4a8ecc65f23b115de3ad87e50aed582e175928eac13188c38352018caa4802afbc5bb08fa167a866c5b50f12433445855cf8f123d6ca3755bf8956127c28b85ac9d7b001c001814e80b301648b28ebc8bff17fc23385868db30e7c36c4ee3874e4cf4771922c9cd339a40a98de0a86b0e54a1a484f8776213a48dc3a9123547962e591e4a2d70e54a48402f805e45aa7d5c38d1f5556f6060885ca49b066c92655b7806a472a1fac57b07e938861df8e20a5eb001c97a4625875e1892ad6c5c92b6d069e32081a69a8f191488b438f871e351a31bc4a90c6d4e9637793a484bf0e6c12f41c9831e0722716c0b71c5954c61db95309b3b0e046ce47f5871a1fd2974c3a525d156661c69598a8df0e6ca3746af872a1aba967c395259d4fd62eb93f4a337190c8cd545b8756516aac6c5e321363d9c971477b85da1deaac4c3f70e0202f4a228f8d26c94bfe2da92ff176656245608ba92ab30344aac85f2a5ff16d4ac48ac10b16163cac68b9b0bc60ed45d480d10be64abc47e83ab202e2e3426987c525fd56362da958915820e9c9578ba8ab1316d4ad4818317355616121946a92170e942c5858f09a63e9c46e837b121555961da8392aa9b176c97555078c42186435154e985b6532aa56c0ef106a240c2f954a9a2c205a2a4bc31706dd52060678e7a9307276c0678982a8ef4ecc1539024a88f066c0ca83209bcf0d9c6f350aba15656ca9d0c39927421f7a9c8c5b90f0e56fa96bc5b524330e64b0588b0a26f4034ad94fc59f8a0e049b14a138baa42da4e5cf9f252525de1d383a312ed26f62ea89b38b6a17ba06dc28d1db1) (q (ReplayFast.packedGroup 6 0xdf45178f9f293e4f6250ac5d3146d27ae4bf88e512ba46441be8e6d0ba6060c51b49df87821f147d8454b9192152c2e995bb07320f0c2f187d9264641dc4ef87c51429277e46b880b1c42277a4d5c5b5135523263ec88d7119229246ee858b14f640244ca8021140e1e241e688d707be0f8445288a9202e207c3e787ab2766202c387872f09ae034c4f5500991ae23246ee8a7b0b16586c5244f8f9c42202a6eec8d71bba265446b88c914920e9c0ae83990faa0f8c1f083c914fe22926eec8c90bc60f0446b8a490fb20084503804d11621eac4b187f9115e202c3978ddc9193235c4648803153923262f188d707be0f840c189952012162c2dc8a8714f603447c7931f099e0eac09288d9143a232421fc7c5087e45442be8a60a013235c0c1899502ba1f541f183e10042281c458895714ff20ec2ed8a7a94d30f8c1f0815d0baa45ba531c4fd027a04548314a318b660f741f183e11462125435f95a30efa143452bc81b0be528c646695f8905317544144a1191aa17ca4dac3df07c226ce2e984ce92f315f478049698b660f741f08a57281523c646b88f1150e16dc53448f18b6216cc531482982ba0f841f187d50b6a20a447f89b28a9716d41cc8978811b0234478854b12d2049480495a91369275e2da9137116126d62e883df07c2409406085f3230e28da1c2c5ef121222bc1f183e1136a45bc1c2837d079126d61c3837f079126a62d985ef1202211c47e901711da26a42d98a309353028c2e385b307be0f8450883b9015a26d40b48107283a26a451b8a7f24be133406089d70e1e40da804c08d11e2152c4b48e2d91ae062a4bcc3e307c242bc1c2838722dd25a6099812f024a17441ee83e1030626344bc85c7201205a40839149130a16cc47685ef015a23fc4808e2d12d62334423819b048a1254a0e86bf12d20b2c13f51498b8e40240b48107075e0f8c1ef85f311fa240471688db108e066caa8941d09121eac4b4836906ba4a640708391014140262e880a311da261405980b9075e0f8c1ef85f314e223f44b488db06d255443d5835d06be0bac0ee801e9c5b0f8c1ef88fd1202236c4239551283a1eac4b48369254523b61ee83e10b6623b22a5c8f107be0f8c2e8854b201224042f948f191ae23c44ca818314920f34452901711b638b42eb8a7a9c5b235c1f183df07c2152c2a481250f5640949d980c10e1e4bb26eed07713d536d6397937e91e3235c2ec8e2d11e221648ab80d114f519462e686512816010c8a484150c9a568a6d9c9a30306295252bc0a311db295c24b408d811a23b46d988d71bba36d44ca525f87be0f8406985ed230f23542674ddd8306377273dc8d7004137766ee8db58ba236d49354ddd91ae3adc5244db591fe1da44bf4db391ae0f8c1ef83e1154a268c2e8926b11fa405c46d854b0a9204943d590252766030438784d7150123b646885d10a8216c42e6850311ae0f741f183e124d6161447e88ff0ed2143c28681070efa05a4ad18ddd1b6a36cc41d48d191ae0f743ff8a490042281c1e688d1113b04448c3408d91ae0f8c1f0815d011a17640978e2d11da23c4804885902e60e1c44e85b114921ffc5524a5b8306264246bc60311ad25fe1ee83e31cf5235e402897f11ae28a403d8a5aa453121c0cb443f8d160f741ef843ea3bb234428951878f1e144a8c0d5430d4125fe46b9181030a25fa8c0c8d700f6180c52dc60514b5441e2ee9614a0cf1e741fb4a5b87ba0f7c833497f92fe441c52d50679bde3db48338f60a28f268c7c78a80a20f0e9c7c7c0d11f1d436e3d58548a07f1e242dd92329fe31df4ad1408d8bb238b404693d29f4b228c49d4f9982661aba46bc1851f4a137c26c8f9911ae26144cd87fd13460e642dd8ff09f4b235c7d2903ea167100c961504f844e089423c504b87ba0f7c1fd8e39090e3d7c2118198a07f06143fe89a29fe70de48744fd1915e20944fd4fa59fa216047d24ff187ba0f84369922925013f460c28f9911ae0e641ee8fa51002266c1e688a71f3e4a044c283fb1ec13e967cc88d7030a3adc4c64fa38efa1f8435f94369f33235c0c4818512f9235e3fe88d69f1f0f7c1f085db209605d2747c6bf2b4529fe1ef83e1099d23b62ec815d07c60f849c488ec91af235c4028a55074e0f344528f9727762a02539c11f1f4929961d392ea93ff0e6496c48ed91da38b246bc8d70b16176c2ec8f8f074e20047ee8a7314fe29dc4ff8e8f246527fe1cc83cb245e48cc45386d30efa3e7c5328fa51162047c4ff4f8f900a28da46bc8050bbe180c0ae83e307be0f847cc8fa3146e133c98f88d7024a04b409793891422290c7c78a3c9f47034451b4f998bbe180c1cc83a729ba0344a488fdd25d604940968a7314ee28547c7c7c522a13ade1ee83e30f0e16e486d932a9d1f1df471c41378f6a0eac09b90a49cdb16e47364e7b8f0e16e42864e6d87ba0f8c1f087d50f0e461c44e4e2d87c60f7c097854a9b8f179490445138a26163428a4c6598ca034c0678b4498cb31940688aea99e30cb40134c9f82c652e40914aa9859a06b434d82369547131c81f4a5d84da4ed24a7c343136107a6200818080933a742e3811f275e29740f480488b4f4ebc08f906d04da0c6a024c09707720b94190803d04da47144c780490a7a422c30985a7003e093c06c818083d3061401081e92abe) (ReplayFast.packedGroup 6 0x9642ed8d7884b342dc1738cf284031e241ce928128de1f746b28c1b0d7e02f4afd41ef80a236440108cb7073a2d440ae83b518de033c1d688031b1e0f6c1ec87891e1238c438689410b8e39fc7fe81ef1de2162c458895712ba257c43d8889106a3674180810702a64d5a0f7c789073a1f5442888551f3e21fc940946f0fba36746b28c1b0d7e205405e825880a3200c4f68a1d00a20f6c10085d50b6a571450695d30be223fc7cf8a070d8217542da85f1120620d447f8f9f2ba60ec44db82431f860e4c1768a1700f203bc07680a3018207ba50bc8b116f926de50b89b6940f17542da85f1120620d45138a0719ca28a603c8db6944f17542da85f111fe3e7c47e8f972ba60d944db82432a62030413281750d7e1b4c1bb93930fbe1e246514a0d8b6a2ec467a80790bde23fc4808f9f108e22c40ac941d1972049408383651d3a0b941f285a722b108062ea85b5076257141ec82012ba617c447e88ff1f2e3e7c17386c197c622c454b8c8085cf075c50642018baa16d467a85ef03ae3d9447f80c11f3e209c458812522c632e2028c3db011a2d4c14282e7157601e42f9868d1206240441a886f126e211c40f80ed040608049088fe902b21f443e980510c76199436081d4943b2d546c983db143a2ecc03c85f30d1a240c43789371416080439f8c1f038a1c3c30f4a1d8baa0ec42f988fd1f2e42dc67b8a1583ae0da4506cf650182488a4f6c803141a27b41ed85b5142a57144de88fd11fe3e5c7cf92d3116230d46158365142f3a741728f010b4e161250ac5d50b6a57141ec89bd11fa23fc7cb8f9f25a622c46388c2b2ba62f140d48c3514223a724f6cb5307b62b9c1738abb00f217cc3468903106a21bc49b80ed131708041468fe885cf0ed42da85f311fe240c7cf89372bde22c45698afb03520dac5088fd7072609f417386bf13da262a508d45d2a161df40b193cf0fb528365aa934518e5281e2da95c51711280606783ad25b926de60f8bd50b6a26dc4de49f987ca4bec31249f18f5621f24f5c97b14a52736051940a936b51e485b49a982224c024d1ce9d06ca1b1c0db945c93371bf41a1499584864dfc70d89918e1e0304901414f81fe053a4c6d191201a49aa0a7c06b029d26161219589057e4e6a4c0c11702bd23c633d88f092ff121c244897d93aa11024bac32529e226024b4c7c507c907be0f7849c91e340ac21988ed80d2409246bc3bb0f7a1fe2468c4fb28a50f7e9d984f50bce40941ef857291931f147104841820e502a414c3a723f11f8e82484d68db3179431381808c0f091c1228f2e8b5f02cc05c801e8a97191432195a28a1f572425f450d8b8e050c313819b216510fe8128dc700d2027420080de87c71b5436c43dd8f124e821c3c5c709ea25d21c2c4f50b8e25f43ce8919023e4ebc303853c86ff18dcad1408d811a235c2a58385154a2a3c2e687ff0bc629241bf89950ff60f3454e88d111522a1c423881f09ea16b41c3940b07c202643be801b0fa61eac345844114c200fc961438791ae178c083811d022e055ca8b812514c240942be809d0802210406f437f91ae1ffc52483a707ba1fec54e837f0b160e1c08383e3150e23c421f8a070fc604b40928829143910fe1ca878f23ba0f221f1c107074e178c46b811f140e56d4ae887e31156287409288cb087d0e1e46b87ff1492502c05188d7074e535c53d437f91ae1ffc52487fb153a0e9c2f183dd07c60dfc73d8a07072a0f2445588a91196211c1c3850f150e1e3c286450f874e0f24454881f11ae13d41f0877d0f9e1f4c3d5868b14c215f42b981252a9a29ea1f0d40b0b9a4f94ad143878bc6235c1ee83e3020e143c5438157024a04b421f8a1c86ff057446b83e307c2238447488af25b20dfc53f4385919202342a583850b620e1c3ff85af2b5228f2414c5e3257e0eec3e28e9d05ca47ec1b183170cf20aac1fb94250e5116be46483850b6602342a583870ffe16bcad48a2e8b5f232427a83850b5e02342a583870ffe4aa4ad685e30b5a122424389d51c5a11062f184f50782189c9d9818129c60f7e2bc857d02690e1e2d885b30b1629bc5468a81070e0f0c4148db2870f295454085e311ae0f7c1f08387144e1f1495f880b1c421c3c4f883a508822834ada88a51f2e405c45f84d724a2268a220ca7903150e1e1d195bb2b6a0f24506839726ea27321c2c08d0a9611041c38a55070a174c54043878306268c5348387228d11063ff88c92b5225fc2f18a1513f2173446b83dd07be0f842f788ff120623343b488cb113a110451e8a2909ea15f42d6904b145e23b44b48495144a0dbc0c58325135125fe2e683dd07c60f7c2f988ff12061da44658441145225f451e8a310a1a143c517877d020e568ca0584b9096612a47b083d71eb925f62e684f50f3a047c4bac57d0a712326046854b152a1ffcad48a429053034450889b48a97235c2a58a8f1192290c4148a5a92d7174c47c48c991ae2a3c41489911d6e2a141cc85b5135628040248a77142e174c1d190ae8a97232441488c90a9627ac4be896b1006266a4b5c9ab12ea25ac4c68a5712fd25ae2da83dd07c24ebc05185f311fe23347cf84972bde26149ba896a93d716d44f588b112c2239c0c19461146d27ae4f581830faa16d42f183e307c227e451e84f5023e4ebc51b80a30ba60f3c8b788ed11fe))) (q (q (ReplayFast.packedGroup 6 0x96412183bf072651142ef909b274a4fbc3bb927d1c4a29dc9ba867d0d7e0af491780c10b1616e4a6e8b4894ef02f4a2283932bb20a02485c30d0d820144400839914ee0e9c5a9890b166d29de1cc83cb114a229c7cb8f9f147a4a0453b4259874e096253bcd5527762cda51ecd7b27762d4a485d37b2501075602888011216075418680510d8229fc53b8c71178a2b9c314922d114a162c7cb8a3d02e929de1e182d301c229fc53b84d9152a034c719490b80a220040ea830d073201440c2890b18c23f04573490b830a242a53bd077115620d4540897716a61c6453b4a819a7a2d0403d94f8921741dc4538f9f14fe0e64a2281071502136454a897701a62d4c38c8fdd12162a3c5a44a9589b241dc4538f9f07322d047ee92c71ae2162c547c58104012a0683b88a9108e2a044bb951716552a06a8b8d3c83ab01444008a80811b02340ea41cf811a073a543c08d253d072604681c88d9702343654001811a000240cc08d10312036046880c91bf023446f460f811a183a407c08d101d205e0468816902702344094a858472443a540c30d00a22a045428a8718ae300c36a8a8d030a2cda546c399019e48f2543c5bb0da64e1c91783a517892a166b3938718392a060c2839914fe2a046b38b5318e216ec06792332c3e0f2c7ee877d197222944558d87023e4ebc7cb8835014605bc53080e7025a352c03c815317ce16045d88e6305ca0852540ca7f07320f2c45288a71f2e3e7c9408c57166e464406792c71aba05bc2c5812d2466587c66d877d19463a74172811f275e09b41904a7f874e0e94573437b81a61c641bd4a7b965629e634587d094ef2b9c5a98b2b1682034c52b4a6f80f603b2534c6d30935289e1d482db2409286e402805086f71b4c4ad873d06f60ddc7d440bb877a1be412182c3143657d49f980bb144d298603d80ee94af01ec34590bc94ab496c68d430d80a206241864a4980f61a2ca9b80ee947b033c0688c60945f37e407449f18df202f491b490d87da144a186c30d10020142186c0510d8224346968a2f077e18144f886bf0daa2fcc12180bd288a4e4c1408393061a13024f8c0510d822c744868a2f1a5a346c30283bf0bbe034451e8a490b02348c2dc87870fb6255c4af8f97126e4eec95a921106ee33245cb8a5517e6256438789f1213529561219445141e3f0c15f9085193d292602886c1145e24341df8605147a29241fd8a5514ad296e237867b2785295e78b82d7209e3d0252ac3fb048602f49ba839321724494ae486ff0ee5292669187871eee3dec3258eb322823efa51ecd2d0bbe341434586031eea3ddc3219180945f0144360890d1a5a2c7468885bb0da6346c9fe8bf3145e4a043ed88b106ee1e1c64893bb1a464ebc42880a329a928be06885db12ae257c7cb9017126e4ad4901921119921c3c9bf8b96921b34b46228b1d075a033c2e0890d1a22346c45f85db29ae1c6442a93330146208449b807b09a61cf4682847b0d7e1364261490d963a31142dd86d3147a028cae08107011a16ec3698a3d01460eb40678a41145e348c9d78c91073a1e244588fa112b648944ab895f0d0a1a24389838905be0b6c7cb887b106a0a3c486816f01da219c9774a3d819e03ac41788311f2e23348c48ef0945f0eb406787870fb6255c4ae895f1f2e239441a8ef102de03b42c981530a211b060c2805086fb1c64069895880a30144360837d145e34ac6c8880b004232dc2f38a3d1c41290eb0c9024945f0df46c886c11a5601444058c6f1af2034c0108cb7145e306c506870f276628f63d58789003528de37c938a945f0e641d28021196e0f147e28d8501a622ac41a95212aa6028c03d8d492c3e16ec6b286f90f01260e7cf87d5291e260c8654a1787320e941e288a70faa48b436a823b26a6260e2c8825e90ff0b0cac2450584860b0c1de85e71c421cbca6183931ff21ddc1a687c886fb56a41be4495aa3a4eca1beca170d820df4028448587523eba1becd1b0ba612141de887f17e6090ca3088fd11fe221c4668f9f145e34b41c982d906fa32441ce90292bba1afc68880bd288a528c140437d8ba616d43ea89831a221b4caee847d25721f6c24a837d014620ec9d785051a45260e1de875304864fcc74e83930bce02f4a2285cb26ea45ecaec953308020a042448487204a1bfc819806b130528be43f8bf328c223fc7cf85b5243e28ba513c62d0ea61b3243fc5d30b6a0e7cae98d2d28c24ff447f8d111f3e1f7c3be85e70e5e26344588d2319224ebc08f917b014602cc9ec8a7109f22e5c00f82c72861121668d85d30b6a3114069946111fa23fc48190171f3e20d45138bf32a4203b4011807300f601e46828b97146e34b438c887f2406134c26a866b090a20ae460882b015d28de34f82cd145e28c69a68dc527ed28be4588c90925f02f44974a27a8c2240c41a88ff1f3e311406985d30b6a0e7cae992912b5e1f84696952101da344435f80a300f634143c087871a452876051849787da125a50bc6c12b5234ba506c3a504764d7499e4a078d8e4eca4f6c97b223918ae1cf862a936f0fec2c395aa90ff518406988fd10f60a4a360c18300a301440c5425987462c32100cfa30fbd07be4528f97277635f2028c0511b2200845a883b5196e07bc4018d8f07b60f64100895712be3e5c41a8259175e01e46db8d7884b3) (ReplayFast.packedGroup 6 0x4e14705824903ca263c545400183aa1fec00046af816e007a0e3c68d24224b343e6419587da1262000c18b0002075469581c7004232dc1e688a9103e211c4558937106a229c3b4888710e6306c1cd8d8f032a359436887251b0a4aa44c090250216049467986af0f564ecc38787330e621cf40cc8e8e9303030406c80d7117303ac0cd89cc8e4b2aec3c78111240e227416f82db060a1f4ca8b865d23fe22e43dc46d18002071c6c78c1b1a5631bc6bc80d30e3228320cac3c10bce02b436b8ae701d61cf411c80c10e1e125209cc4f91301042e8128dbb131d0006ad48000819b04440ab40019a5a071c54e8bf303aa062c2f988ff1202221c4668847021632441cd81951a22346c066832500024ab40609025024a04ec0a081570b5e2102000c39b02d6290405180a9014a502c08386d102ae056c16e8075000244cc09c40cd9a2232442f98901108e240c41a88ff110e179c5208cc906de0b6c368940b01464ab40778a610182033406380771a0a4094092815702220424691880d07f622cc1f98f331e6a12cc25185252b451b460838157060204943c790251a46036406b819a832b16cc05686d714a9042e2f9890314162e5c480881f108e24dc41a88ff119a21cc47e8891050a290417987251a2245ec68d8b4119921b44586940b01464ab40778a610182033406380771a0a409409281570216348c48c83fb0d7e12cc13081951e1d2d069c283671f8e0b941248f8b21d91b4614285f311fe21cc4668903126e282c17987251a2245ec5cb8901103e211c41a88fd11222904586940b014602cc95680ef018203340638077204a04940ab810b1a4624643ce86bf042a1cf41c890810e1e515a085cf930216204c40c886716821cf439f86d10d8a1a143074b418e1e1c549d981d10f560cd2586c107022a055c20093388e4b16cc05686d71502496c24d849904c21d0439e847f00621c9254ecd2d038e0b4c5f98c450476062c2f988fd1206242443d9017106a282c54e8c9107362c341928d1b0ba6034c38c8a6f15f72bec26a4b1d8f1e044498a4b0d992233241b783a905b6369c6d488a095cf02b436b8262953b2fcc2f988fd10f62a746648049270a161468d80d30e3238d41838f26953b0ea468d80d3144b1c6488d47758eea04042804907877e090c1c990fb265a1d4c9f986fd06861b320e3c18b03aa071c12183bd07260b644838d2b004232dc1e688a7110e26146c784e7157636149a18a2505d610048128a0f0676472c8b48bae944b34ac0108cb7079a22a440f8847115621bc1b78eff057e28945d7490783aa071c4c284e7153a56a46888d1b0ba617cc47e89031202405c4378847103e241c6488a25172e0afc4ca8ad386de3bfa512c0790d1a507410182fb0fa5241e1df82431f864fcc48383732b2e49244c5c6fd0dda065a483ccfd0b0a3d020e3c18b120e34ac6c78c6f004232dc1d295b5115621bc49b81d5114e221c452887b15a6262c5128ae7038d262e03c868d1316554a0e3c02118de53c41b78cf31dfe3b5427081c71e022ebc552c5ff274d241ead481d5188a34b4552958903ea241a57dcec7052528f6a5a87ce944b062c16a81f503aa289451e8d2b1b1e31bc573c3cd114e221c452887b004232dc5738ad3874a2b4c6bc838901a649e2573c3cd115620d4452901710f60c946b28d7901a61c6423e8a6f05263b1c2684a3dab52075416a8a9d03ea311451e89078be6240440f8847120620d447e901710f60fdca22877d1a36041c3e785d301a61c6453781570526241c26a4a3d953a28f42f94a7b86ce06a41728e9d2a1648c4a8f8245022a007a512c1d514f634ac6c78c6f00420dbc6798021196e0b6c1e688a7110e2aec6c288ab126e20d45128ad387ee51143be8107299528966b28d792a421c64051873d144a502a55dc78f0222532a53dca7b153b56a46964a7b83aa29ec54e95a9154b17cc6228a3d91fa405c51e4a9d87ee525ca224a3d947a3442540c6890d9e1d0253fc7130d861cf253dca7b2b52332253dd5a903aa53c462285f31202211c40f8a7b1a220fdca22877d020e42443e78ee102ad29ee2f988fd202e28f668d8a1b8ba6034c4b9c719240525be1db9270924f0d343bb8926923b1854753490b8e7e52dc3e6433183920cc2382c81711bd1b06166942288bb083c26241ef88ba130a0eac1d5143634bc3608b55074e07bc1e64259874e25ca0eac90b14fe075418680510d820f344528f97100209645a983a71479096654e83cd114a3e5c4538f9f10e60efc12c8705123a25bca3794b115f525bea378cac923b4ebc1728393014608e448e47058daa523c2dc8d71154a03445a44259953a0f344538f9f0daa432c3be948f0b72162c454881f115624dc4528f971002177c12c873d0e1e426c3d58f6b27de1c144b78a81277629ec26c8581286d25be676896f16912a961cc86d5291e46442c58f9b16912a761cc8ad3074e0f2c4528f972776303254ac77d21952a3e03d80e894ff014418681d5121606141df85df048602f4a22839301f629fc74e82ed152a0d0c5474a958b7e1bfc14086530082195409184c12956180429a4a8fa74a26c253fca770d7e09641cc83c9115624dc4528f97100229fc387873d147929de1df824327260afc53b4a81968225bc6724a77a88a02f453b82810c2a4fcc02081c094ff)) (q (ReplayFast.packedGroup 6 0x1f1442d4ee18c921a82220c55f08813b160cc87ea9d835404a4644b1896216b265bccb7016a007a75bc47708e2191c20a4e6d848e09fa716c0bd0e021302712c3a72b6937ae3b287612a49371634f82cd0fda1d9a6a5c3112b4533963a893b2995b09fc141804114b131ce959873498c3184430a861305e242fa4c2cb73157257545d6490d819e034462f485b8aea11069d98135204910a606280c7188105e63988e3b0e661bf44d740e98bd2062c0bc87fb088210a42f484e70782178c27a8385268617cc481883510b6028c0588c8102c6524c36c92bf01820dbc0748ec11d11216e21485e30b9a13d42d683852686502c42d84c706de38347a08e3f0afa039472e8dde90b70f042f18177013a32e41ef848d257e49f4a4d44418bd2062c1e0817908822d4c2e685e310b6300c4868243130a40942638c7319020014a05804119c9261606c89851b892d4e376899b90c2568a4c2c1770782090c1c985e316a60a9ca3b92bf24f924362f98901108e05e44869025024a32047de940a921b05e422080c11836502c05192ac90b71fec05e9445130a0fdc60d92b310c240942638735195a0dbc9d98c610ac6553a220c5e9031605e42208a630bc6216c05b8c8103d1216e1e0824327e6287c2e6940b121a36744cd93b2888317a40bc87fb0882139c2f98901108e240c41a8e6d29e219441e082f30bc609446a58f611e823bbc1b981f5035202440d3885b01c637ac0518c8102c63a548f88e6e9bd71734a058107121a055c00b8f7c9a9719445318e6d078217342f185e90b12352c64081630d5e4f24212908308e60dcc113854b0d2e37ac2d684fb21c2262c9964deb816218dc24682472b2d352e2f98901108e502c6a58d93820e46148124d4b8b9a0f04a05890d2766178c0608cb907ae16b427d8d4b08e6152c8c5866d1b3a43826a5c0731a4532e635b940e921b1eec3e0898b135e3674a4d444194c60f042e685e3017a511438083f722f632e46b3879b204a091c6a589d51bd505e62f4818b0bc624341e08d9309ea171c2d693430bd2202c75b8179013a110424687c50c26526c88b927d070e3b120bcce250782409436c8c8102f2091471693b29d6f38941e0890d1b26178c27a85c70b5a4d0c05e9445199212243c08107022e066c31384410db2397421f89cf00ce1f144ea84c106de2aa42f989011212211c45783cd06de1d943b095252a2e2e3a6c9d3430bd24ebc0c580a301620f046c94ea7828e04fc00f490d8bd224340c54e9798ce03445764e7b850609fc1039000921b56a44864e6d8782178c95f87c5098e29ec0a28e639cae361a716c75104fd24364868df90e1a17a440583c11c5a028c05880b719021b642f980c102c6240c4808835103e03a43e787ab27661d3c73881531d2d38b671283c10be6240440f87cf0f564ecc3a787511e9209fc141836f06ea0e4410394869bf3447c64b8787191d33de90194b70f9d243648690ad0be6240440f884711fe1da46b183c119ee028c05880b71b271b6406092ac99ef389453183c10bc653846fc85a51b2604940a2815706e6041c9b481b5127233da6c9ce25243e40949378d929c4b1ba437989d51c371d149d94d93a04a298c1e085e329c237e42d185a502ca364c9d985790ea201a452c827e9b2753843d587c50f761f3c1b9877d11d6364c1c889d50e4e1af26fcc169020e3674a0e839329362e6c5ca82450f0e12347da8510921b17a405e9445020e202c37c94e1121a17ca6f5c5790aea4b142d5944c9bbb27542bc490d91fe24043b488472a2e50745c78b9b172a136c3c3890d09813716357940a9b674b0c88a83869b3b0e449b34d93836e5174a4a4d8785ca0d8a6c2caa9032d35f637f86ef032d32de65b801e88bb484c22e4d7b8f8e1efc8754d798b12146c244819a9ae3090c15f827a9a97511408a917b1a95359e38083f720ae0a026a5c0691a9629649f94d5d8dfe0ff4a554d4ba2f6511405e85cb00d2266452c84892a5e0a0437c86ff0dde065c2118d3d89d212fe25f923509851a063e386809a5b4a9c35e4d23a69e17ca68dc7870a2129d67b18deb14ea3d7267bc1430c4e29640504c818162320267ac3a51fb928ae2d184fd145533ce83c803508e907a61de81e882f304f40a181792a0a2eba676c20f23c214d2672c5cd07260a0417886ed09f63cba60dcb552806306a135c4a104d62172664d2c9274932e60a181770c4e32de52c901e88530fdca2285cb0bca13d49a1852d0b5a12242438627033606642148dc6995b050c09e8a5918e5320605b862698e704f43138123016205a42d280a098e3090c15f95148c8319040134bf38bca035c5f9840098c302dc62bc03528153116091801f0162502a61ac98b2b45307e1238280983b2d5460dd0df0245300e00a8bf389fa3cba5f1c0b703560a0a5eac87f13091abe05886ae978b0bac1c94bb380e608b20f6d22103da0f9a5d8c42508e12ebe52c8392972f01a400f4b899e023bfc03c935f0b0d2df698e80552b461854b044b55801e000c0914b538486416464f4b518942139a5a4c0010ffe0752586c4d907f616042384a9d8f1e1f4a0cac195209d295616c95028def1a2c37b807b14c2124c2224a41901e24524e6c3751dfd000600089818ffa0752435c14f05651f360e98725902e21aa368c3bd0efa45ec3ca879b05ca) (ReplayFast.packedGroup 6 0x35747d1407181d2200c07483db0dd21ea400985e909ce02f455494450bc601c422f846908a656dc2ba85711f461bfca554071aa5615f422785f311fe3e7ca2281070ffe4bfc5b6811b022a32dc6568071145607b2656c5f31202211c8c24aa9830603a24dfc4230cde15d24a1c391020a29622d0d18d0b411b061ed86c09257178c95f485b88ee11c432390d09013550c8cd86a28f5303a42f486e9100613a23b9c4c729fa1b62374d0bf23ad1b061ec8efe8d031f141ef426b828a216a009c01301d207860c180e08027078413580130d0215f40408083027232da340c0e91006004c13581e10bd2170c27a80bd09d2178c66482098b86178c0d584f5288a45dc2958d790982018c37f8ddc835713d40d5835d010d004e13581e101d20f4c88e82cb002624ac360808101061a7c09f85c702d2066c08b8cad048a122c3a286f320fe529c0cb820908461a02360c80909ea0f4c16587a90b8e4d0c04381dd0e920d64360835f072210446bd87730dd214f40b1827e9257004c13581e109ea03a4165892b0afa0204041813f0b8e05a408b8cad09164b4486e492b802609ac0f0911d0f524d0c04381dd1ec51ea6770917727c5004e0748803002514de2f994391201004e07487ff002506ae01c80350a6d004e13581e109ea03a41e9911d0596178c0d587a90afa430c043800d001e018c2e385790b5a1eec24686b30026526a3d4c92b05960f4c2f181ab06ba021c27a87a91286058c27a856f09ea171c1c386af248e26fa4a1c459089a08bc0d481ad04da058c1c987730a7524ae2f1835d059613d42e38169022e465465645a19cda1cd21aec05f00c648220d5c033000606ac49582832a323b4a135c0e907a6447416585a104d6488c37c8aa926263f5c82587c706ba4e4a135c5a10bd203a488e81e1100613d41e982cb017a2174274857d1c720fec0af931d293609ac0cc84230d2e11d2135c85d0bc61ea41358235035211446a3856e8b43078407483d3223a0b2c2f485a1128620245548fc10afa1a7c92982350356077c0ee904923d21d6c3a7835d20fe0d3469681969f833f04271885c9f833b847e0813f03ba0d7c2af80709f832aa481e81df208215d43df8fc1069940f6554874906be08d4116914706b2445c3aa841304da4934ae486bc92870b2c4a184e7059621747709189027d250e275894310b93b860a3813e9287178c95f813f03ba451a2d0c1e109ea03a41e9911d059617a4770857d23f6250c4048aa90d3e08d49a68509207a48242ba85a1222e14e48eec1632a5540f628484f503e601ac2b7903d23fe168430e90390f4614e24a1c3d30596139c42e87ff0afa13d42f187a9046a08b434e81a904da0e4c3b991dd241245444a1927d0a75477627a81632a0a14ec4a1856e9dc317a42718ee0a1bf2bb49498ada9dc303a4165911d21be03a4165885d223a3b848ee8aa9082220240f083d309ea171c0b180b10a6e14f48aa8637091a4e0c3b9949aa3bb0b2c00181ab24a656541164ee181d20f4c88e82cb0bd213ac86f85e327da08d4aa18ee083c303a42f491dd240a078491080bd288a489401a845323f1489605e84e90df253845aa91b0a443078490291dd01d20f4c88e82cb2442136c911c5e3257e1f149118fd72095488e0d593132bb646320f0d20523ba03a40f0922308d2114c0408083196e060ca2284fd20724522911c1e1240a477407485e9059602f427486f9262653840438b55288947ee1658003035647ea0f0d20523ba488488e80e9244a113c233922303c148960749205017a0b2ca9552238596060ca22913b207243fc035923aa443481407482cb0bd202f42c4952a86bb0e44123835d0f7e065a3bdc4fb0ef547fe2f291fea40b03a44019204a42707cc2b852058bd2139c8ee51ff827a29648c351fba4a608b434b903ca0970d7c1ae82eb03ba32da0f0c5e307a60b2c9298235269a06b44958fa303c2412a8fccfd7145547a609f885ca3c310940384a2b8bc61f142bc83e51455477607482cb23af447477f5189884a07740385187aa3a42bc2b7516988e211dc01f869d082904fe3578163027e582a8a4c5e30ae11dee3df877a9dc308d4770822ca28f08d41168649127d0fae52c83ea8f53178c49585090f51412e8258578a2873aa476d81f91e4543ee06790faa283005400394030db1373e6e7827ea26f0e4c85795010ae544ce0488f4303f23b7a258c06700ba08d2135c27b050609ac258511f8c22450a88ec3d901d144561d882432bf642f4af98702a1f703446334ed39da60a0a875c05d23d12dce0698b3e96db2db45008ab9156242345604b6d96e62ddc8468b6c8917091c00f848b0141437e42e8163210539be7378def02a63a5285fc3db01d142f613f864f04f542ce83f8d7ca15f4ec41c940a1803e1abc05050638b6a16cc62e504b89f64ec48705049827e29641a846c18d361b02815c13d05e140a66638cc307de3302778d0291de22c62814c0d101a62b7a806c46f007211da804c2b723ae1d9a800c5a326ed3f5e0a3813f196d3f06123819684df091c1374fbf8cf619bc23b4fa38fda3e8a7dac4f50ade01b48a84fb19afa4f9a7d4c5c9135d3e8e9d289d49f37174c23e84ce9ebb178c7ae4f8b868600227aec7c5257e3d742ba4f638f8a0d7a7aec70f082e1352464c5e311913bc60678c4090b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46142ea85b30be223f4481893711fe3e7c80b873b0ffe17542d985f111fa3e5c85b907517d209940688be08e77200c2d987c512561ffc3878709145646f4609873b004a1f2c3ed5185900616cc2ea85f111fa405c8c2892b0ffe1c3c5158c1111f2360a515c0d1145528561628a14a3af075c1194a839202207c481893724221a3435f8a82a37b304c3698c10a3372b644588ac4a1c70edc871518d84960ad2541ca832b45461e4ea8e2092db028c4b6518591fa3e5c85b8be6a2ef0d9431e462b8e3218aa864cf5b11613e36942801e914716cc47388a324e92d7640c88bc81d32d740098f8d178203a48bb8c5b0be623fc7cf95ef0ffe31727c6cf8d01d2060c3ff858b260655f27c6c0e916ba28048bb85e909ce060c0708b3301a60f6c7194bc98ffe35ba5aecf8d22ee46145ae80ad07d231e436b85f311fe233495c8c6687d316cc1f44b5da30a45dc0098f8d01d22f245e586d30be623fc4818f9f126e4a4c864921117761df43c38b5d17860dac27a85c7023e0e1cac3518581d23e348bb9187015a16cc50092ad01a6060c8c251878026060c8c3518994821a428c3c5f311fa405c2d98a0115ae286c5675185a5222d1a8bbc80301d144e65ad926115ad4476ae28ceaa1f3360c9308c10a1bb2bdc4588b4681b7036c7195049a092123285fc6d30dae2b6283ac6d30dae2fa2838d2130add412e1ed8234a0931aec1c94f8d8ffe03a2050ca59014129a62dd8a688b9f1f54afb45a587b2173a046c5ab0b49015e02b808c83f707ec7c644418ac2110281ec5d32ba50c363ec830c8b4f0e442d343af875e438a1a5c34b29ed3f060098b489bcf01743044a0f8486283a54bc3b71bcd18f61608a96805f18f401742658baa09922e7c3db20e116962d285ce811b19a40464f8d887641d2797c02b22711b361de86cc9e330e941d38aea9df30a2440a4e4f9f7a05a260dd5db0e6925ae667926117b903a607491228993262c7f843e991f2498436f85951df103a6ad48c1b07d2343469085f311fe3e7c93080e917dd0fa660d95790ba625ac68b85f111fe3e7c07484c917da0fa4687496b983625aa4e5c5d30be223e447f89cb179d132634084c892d755e42e985ed11fa405c4b584c89c8f02b4a90496b8bca4afc263870f12d5306e2f2801309924afc34084c724de0c1c87c8e9d1836502a717c6d70e79381e1cb90ce92d7030451546b794c216cc4188835119a240c93a44c98992004c195d5a901c253c493790f901820cac3fd95790d6e0f3c2e988fd11fe240c48090171f3e20d440f80eb12d602b49018bf90e1e4a4c9d98bcf0f564ebc92c8bf092d755e45f68d17252656bc6458787275e343a195d26f21f203042f482d309ce381c76c894b1d0225ac569832b11fa17ca569cbbf015a30fa195d01710f60cac50d80ad17ed0cae68a8bed19861c6411d832b052925ae68680ad17dd1ade6908ad31881132635b80130ff656a4264896b1895132635b80130ff656a4abc85e909921d3c3b28e2f0ba60f3c0698903280a20d4039818b2a4240949d980a30ac654aa717cad31a41132635b87fb002656a42648d2117f2345c62580d32ad9132635b87fb2af2004c2f4896b15a6174c0698e33280a062c3a8876319ca01cca7890251c9e158c2b68e4708ee1324717496b98822efc4b58c3e9c5f2b4c2e983cf01a623f47258e2f280a405c26784d308760a245f5895319fd2b4e686929117dd1ade00991230bd2202c2e6902529e20f0427382d315a63c6462b91cb0db21adc7c686511e5e3b841aa8f409f1b17342f284f5070a15f42d6809f230d3cbea058c570b9a43fc78b846d22aa027ca97917d045d1ade2f284230ace15b42d693b30d6e1cd278cc5cd204a179442e8ed31dc211c432884f5237a1432770c5631cda4552769c5e50ace15b42d68e6d918a4eca569c01305a617a456983850b123c5a71bc0331cb938ae4cc940a9bd7315c118403d8386010401e940a98af00cc62b4dddaa8634b232bc1b30cae00e41184ddb845e476c11a41e184860782228c5e3257e1f142284d7ba15e580a6bcc57d22a11a060a286809abb37ac77f47738ce215ba0f5d28d098e07ac3b94bafaa022eba696c54b0d4133c63348cf0995b188c1784b6d84860cfa554c3ff08e526fe4df86a29457174c90149eb8d36065a4e1c57d0add07e67138e3703f238aa404ced903f23c623f4c3af20fd1ea62be90c283c3078c0f083928ddf090c9e2824311ea07641a182ef196d1ba62f187ed0af108261608ddb03c6270a0f6c7e90dda3cba009c0e90026178c0f68209257e1ccc1d882c1048641fc6be9392841307b4074880300260ec416082430bd20f6454b948d215e29dc2e59445017a1bbcb01931d20b249f464f827b09122d441f38e3903364c2c10481d9228d117e263814508a30abc1af41ed81d2004c1ec88030bd2139c1608efe83c30bb40f289ea82371e3c5a7407181a62ada009c0e9100617a407483db0dd21ea400984e700e213d46cc8e390b863e34b0184e716a2128c14140718dd217a4273807101d20f641ed87a90026178c55480bd288a046c3e292bf0b4219e4336835f2b6e549208dc5e307a60f641ed845f03da07842348453023507860f085e3023653ec228952488bf40e4adb93ed16aa2024a9241e188ce5492038c0e903c201c208dc5750ae2) (q (ReplayFast.packedGroup 6 0x367c9018f9b22de0f6c2a2854301b6388c729835702991bde2d98fc10ba217b44818937119620d447e8891168a5774369849106ee0de490886f721d22adc5938b09059629224c8c5b30ba217b447e8f97273a28e48ab92d506ee3194aee8c66893b00fc86f948d05b20b0440185b31f8217442f68903106a23fc7cf88fd202e17a4273905f21ba265424e814d162604cc1ec8e88893b08244c8849c932b16cc7e085d10bda240c49b88ff1f3e23f44489017219a4d6caee86d306ee48448748ab1132a2bba82fc2c1100616cc7e085d10bda23f47cb9157061e4b5406091150412028c5f3905f2239437e40190df1f8129261b48f011dfe17fc227846908b6292286fc5b30ba217b447f8f9f11fa405c7cb915b21ba437c50d90cd16b5456e9ce915b22cb4b54633515ba73a455c0689293185143369498afea0bf16cc2e885ed11fe3e7c466935b2bba1b4c1bb925b14722bda535c2e5023e4ebc490836714d50b9e1da82c505cd40c6083811d022e055c09281e8982f305c6c6501d89da2872133c2672a15398e1e085e72a864ecc82f8f6b27de493419049a38a0a179c1e0815902ae01cc0838a312a861d543a5937d20be4eca0efc2e507760d9c0ef41b583524e1412283bb05ca526c0db81b50d8e263c9d98e632049077e90683b30f86077c83d43e587760b941c9824529360d94a8f89a321da0f94035907a90834d0c0f481250282055c35788409fe71e3ca3d4ee19202207c48189370d1a3fa4a6787d09dbb0e8c7f993229da709248714a1d8b8e05a450e853c9ac322448744cdf85ca0d9c0d4831b2ace4832653cc710802283a604d5dd1825301e0d48d7097e7041c9704be1847e03140494bdf815a1b5c3a082611dba03ba5e8c2e506ce49944c7933e95a72fe42488bf087d32b4c62583e9177d23e65e788f9192d294e529907f0de625ec316915a979341640914a538586090c1dc95f5016207841c982b301b2294a5d2c49118852d96099940094933bf477d8dcd1e0647648b2918e893b12749bf80c123da2b022f5c5eb1202211c481886f00f25074a0282fb051a07fa50ac1e50c3d2326690926117dd15b61d68a3888bf40c415e403fab5200fa132c8c9101506ce1d183a7160d03a603c8d22807f117c13280e90bd2004c5f6803f1a2a17cc47f89031202221c7cf8a0b108e57bc5c88d170ada0ef42f281b31986139c50a8d0f1456322c52490250182035c06c92ad014638aa524c5cd024a149c0ac815719fe01cc083940b1dc23b4c8b44a159a2a0e141b78f410afa377467f87af8d163d0a0d9c01304ca117c01f8d150be62fb447f8f9f2bde345c2b680e90366131a01fc7fb08be099407480130ada17945f68d172af20e7c71087ab219a21f42f98c8b1a1e23fc53184f50b8e4ebc08f8f9f2c0637643ef8099003e1df401f853c8d970e7c949919119160124687456d8bd2062c22fc1830026200c132845f16762b342f988ff1f3e57bc3ff8b3c88bf099440180130ada175436585f311fa3e5c85b845f2ba61eba365c265100603a4009856d0baa17cc47e89031f2e1b2cae98a0b0ffe24ee1d88a1517491b2e2f98903106a23fc7cf8c010ffe1f140688c0923da16d43658a9716c915b62ea8bc9180e178c2da89bd073e2634ae288ff1ac2337c7cf84f50b8e24ac2b685ad118a4eba451d00b22a91ebe3ff8ce08d9757bc4588bd08adb2f249498ca688bf2b3485b8bde84cb56a413241b382ee17341de87c512561144a3b8731055a0abc5f98e9d20fe315c1ba83430a9606ca202c40501061a7423a426597c209942f280e90bd2139c22f901d0ffe46148cd856d204a0304ab6456d8b660494056856d0ba64d2c47f89031202233441a8847103e496c36e86bf0dae568c526877d0a4e1f3c3e987b30f5e1b2a2b6c0ad1a3e1b5c2f988a314923fd4a5688ff127634043878073119a1d0484d84990d0615b48c6519b8b662f9c66286d70be602b4a6a88fea30b1ffc2f484e7002617942d98bf717de17cc2e9847d11fa23fc4809017119a211c40f9185204a030490189b30e1e105c84d87ab0fa21a0c39c868b280a489c5f58073231b0fb423951858ffe2fbc2e681250a4e05640ab8beb00e6041ca0580a31da63b8485d83ed08e140765f0901d04c941d636b8d34a03b17a444f445f8bca0ef426387c51256051415382af08be361c1b183d906ea202c17682eb068607a42a58c57036706cc1184be184ca03a4ad485e51c421eac464880317c21cbc3fd8737050a17a405683e9199e17cc53888ff12022e6c466881f058e1f3c3e886330d06348495c86bf0ece138c21a85f311fa224495694ad018223bc95e902497c3179471087ab10061fec0098bf90be643344808bcf103e1f3c92c877d17e213d42e393af023e580c04c80bf007e4072515c39b05b6044494e487799724634246473b858e1cb47f145f18336502a132c5e90316099400988030be21ffc85f873b015a0fa44518a71295a24ec43b8ac100e61d041308683033a494a39dc5e9002609943ff88030be216cc2f988ff12063e7c49b8709217e466c56c92110fb62ab43be878706d62b447a28f4f0b8e047c987901c8be32b5c05683e90ffe2d6a132c5e9031617542d985f111fa3e5c85b8903126e23fc4668013230a099405686d711f24ae439e870f12561ffc67542658026) (ReplayFast.packedGroup 6 0x23fc3b488cd0b660cac24c8bcf07d217ae7f98bf0893317cc481893711fe23342d980ad0dae12643a0925b295a1adc1f6868300e611cc68043e997de1f3c818877d281625b4ad1432b8be6240440f88ff119a2fdc68f87cf015a1df474792b8812717a406d81790a8a00fc00080110ff6139c2f98901108e240c49b883511fa405c43d89090ba20b4c78b858507d22a0c195870f0fda3fd439f8f210d7e1b5c32e87b50f5a24640498bbe865700fc2a285f302f2240c41a80db000200443fd83e9150617a427382d31e2e161c21a93b31e3a23c478985eb29e20cac76c89551c6517ae3d585f30ff60b4c480881f0f9e1df4ad18eff0692443ca6c902487d32fdc68f8e47189100462f988ff1f3e17a4464880b0be6240440f8847120620d447f8f9f119a23f444890170bce1cdc00883e91c421eac2f5896b0266505c0ac85270fa20cd431988ee8bd7179c71087ab0e5e17cc481883511fe3e7c1e087bd0f8617ac024938515a6092499a926117a22e6a2f5c5d10be6240440f8847120620d447f8769119a16cc47c89cb1fe62fe43e787d11a5202b499a877d0d06171c81892b921762e6c35f83ed03ae0b1c952853d056a50c406b84f9071e195c00f40118ba216cc723940915121c740698ad317f21c3c008850313964ecc02493af0f5625ac051946921763fac3e84491a5ee1cd433c86248853568c7bd86bf2bfd0d5664a8ff31a4d0a2e747873c82f317a401f854509221fec06d83c109ce1734214828b06aa4ecc38781790b663f042e885ed1202207c47f88cd11fa405c2f4863d15061bdc3da8f7d0bd6161237bcc3315123312329c005000602dc71543558b663f042e885ed11fa236c47f88cd1202211c40f8545092217a401f87fb01b6139c21487ab090223c414583c1150617ac32885851e8200fc2f485851ec20dcc1aa87cf0fa206a4814868b01224c34a3445eb84a2140c67e93af12324c9405186bf0fa20244a9684988903347c5f3847d0266505ca34854d1f921df408384ed143a349a145c4290bd23f043fd85b30ba217b448088470bce0dbc7a085850b0e10d4145870f0fda3d2c240948d20624514a49940a890316cc2e885ed1202211c481893711fa405c43d890929e218f476f866915061ed43d6809318650a2e2d98fc10ba217b44808847120620d42f383c127663d1c3d588f11e760a2ca4690312a0a502c7338e89014647c2145c5cd0b663f042e885ed1202207c481893711fa2244a788edf05161f3c0e387d10efa255434195a31a463bfc039943b05a90a2e6248c9517ce0a2c98b44298bd21fec2148a6b1f8629ec2c282d51e2d10a63fd85e7078217ac387842904865234399873120fe0bac4c581972b46194c3cc88ad050110a62e685b31f8217442f68901103e211c481893711fe1da447e901710f6242431e8a8308521f3c3be95a30d7e3fd2214c3250f621eb40498c41184a11f49018ff3099a03040638c430a8e40949a1815902ae050409d93e100ee039408486af06a2148c701409394fe2a2439f8a811466323446f860f23761bdc0ac815700ee01d40848817090208fc21480a701251bde092913f204a0304149463d9a3e2a2462445eb9f8216cc2e885ed1202207c9d987ab132624a4ad144918a8a036c01f90ad0a0a1cdc2d98fc10ba217b44808847120620d42f5863d092234846258ccf281204cc5cd82cd1345124628287370b663f042e885ed1202207c42388fd11b622442488c3302662d94a0b87b5066a1f442a885270f0a578a248c5050b663f042e885ed1202207c4238903106a23f4448901709221bdc3bf847d1512034c38793b30f5626441668995198e04cc4d149958352047c9d78e63014640b451849918b6617442f68901103e23fc46688fd11b62e144c88133282e047c2a6877d20391dfe68c8b93198a047c0d48133282e1ed41d4877d26920cca37bcb652812331231ec5b30ba217b447e88910c7a312c64b849d199d18f62d985d10bda240440f8903106a23f480b863d0dee502454480d30e1e1c6c38e801127661eac4eb87cf0fa227dc3bf87852311121609984848bd714142d98fc10ba217b448188350bd6012453d89911a42312ca048b9a932316cc2e885ed120620d44c8899528122e924cac491172926462488d188bd7141439b85b31f8217442f68901103e23f480b899114a234846258c971512034c387871b0e3a00449d987ab0f9e1f443c1878d0bd646224c8c5050b663f042e885ed120620d447e90170c7a1bdc54480d30e1e00449d989871322275c6448dc528122de24c8cfc10ba216cc2f688fd202e18f428286f715121c3c9d989870bce0f042f487650ec2275c2488c8f0b8e4d0c4ca8b79132240949f0951c932b07d41ba8b889323500c1f584b1268e0cf40d6949b0d8d1bde4eb8c248c7b275c64645458306036a24ec1330f6a121206dc5e903161ffc06d88030e1216cc01f81d50ba217b447f8f9f0bd2139c24e9139217e3cda24ec5b30ba217b447f8f9f10e623f47cb8a3925aa0e0c1bb90f915ce302206dc7ff093a036c2a1c3d90c79036e24e803f100616cc7e085d10bda23f480b85e909ce264406d8b4716b6286c57640db8b663f042e885ed11fe3e7c47e8891202e1f5437b80db2bba1b4c50d837706f21f6c874877d07ca2b7206dc47d01c217442d98c6515d6))) (q (ReplayFast.packedGroup 6 0x26263ca8989068641ec7b381e507652646ad685c90e621ccc1a1819909ee1fccb0784b50a791fbead683bf0b923d9c94b82b70722076c705819909ee43c4b07853d0fde12d24c4c7ed1ece1b1a4b6c6eb0df61b1a4b5cff1060924ee387800892530e4c15583628b2f22942cb9576807b1734933803c902b108c39a4179910e205411c817892370e441748a9091f3067c5c548f7937e1aa23bfc2d928791c4e77c8ed48d871c543888a8689e72754468447f88fe1c4c361824109e5064eaa1877f0d4506460c88193113523be1cf8fa0919313bc68d48ad92362294867483daa12452a382c705226920de6d483a505b62624703481d9fa60c12404c6c70ff11e161b782348d9b0bbc366477f8dfa19143f5474986ea438c1b94705a49617aa365c2430bdb0edc5e245eb8cee410415b45b38d1a4f1a214c4790ce211c21bfc7891e110a5e342868b0841099e9a1819b0413487400f40e3869e326a06dc0e30226036c008803f0bd2000414b818b0bce0dfa089c7ff01c7036c008803f0bd20144104829701c6345c2f988fd121222444578edc81c717a401f80510022036c0d98209052e16d4ad98901108e2d9448488af2c0a28b440f88fd11b6224409985d105e61ed4a3494170f0e15342a887d1066a0564687859b09e2013c3308077275e044c051883d01c620345f081d08413060c0d985e9007e014406d80110b66099c10482672b6610a447e890106d62244423881f0f6a0cd43e88159038a1a0c039904a8b67099c2d942098b1a17b4abe41b3841200fc5a480db00221ffc0d985e7052e0dfe09985cd0ba21ed42f988fd1202236c423881f0a9a055ca0b84ed020e1df42d6837f28150a5ead48cc284130044104829685cf0b6c1734209830600fc5a480db00220822214d5c52b662ad421489008b67338458385b5104e034466c4209841216cc09085ea85cf0e8c54f8d61114906ce00880db007e0b9c13381b318fa2bd4328c5ed0b1a57120d9c651036645acada8b07114a0b6c6b04651962e048466142e799b62cdc6518d11025a17541ca8a6484cf04cc0978b06841331f457a8a9b1951036e1048011007e17a413382e7009219442c285f3121222bc1e6800100921fec2f988ff0ed223f42e685d1270a0b942f38d0f2ad6345406d84ef15062e441b3926524622d041698dab1b5a20ec23d85ad0d96025c05f46cb86ce502c7158107022a026c98a85012a561df441b835a8ca3082432882e70092358c01f826721560002328c20905ce01246b1803f04ce0004ad988ff1f3e00442f48d17101634343658bed243e29ec61f8b9101a603a2173c267002200fc00082e72b52322c68783158f1e044440e42e7ab52099c10482e70ff6179c1dd8011191634542f988ff120624045418873126e211c40f8b910ca230fc81881d72816028c35b8bed07364ab406087052b461afc39e82630e1e0c52382c77d0f321e4c3e7834329691adea4682eb194d194601f826705ce00043fd80110be623f480b8d150ba2343432886578e32034c7ca46518022345401f80010be6240c49b883511fa405c2e885e91a1a139c38c80d32a423fd439f940514ae135405186bf0d0601cc67f84172816568c848847685cf099c0088297807e0004ad48c8b13ae345a133c1830413448c3ff82091d3a200c1b28011007e17a414b82e7167a2cecabe95b311fe1da47cf95ef159a0f943be8651166a337c7e68ab5020e099c5c446518b4e0b2c0d48a1085cf200c008820906ca0a5c2f9865111fa3e5c99783ad22ae04bc2e88e9d05ca00fc2f4865705ce169c2c284e71d2a0f6c746801d239656f232bcc5d18b60b3c5e0465187ca45dc3be88fd11fe3e5c7cf932f06ee0eb483187df18b918f61dd87f911ee0d8a104d1230ffe08222b6d5a71bb2052a104c011007e18f4104856d0d6e00fc008863d0ada082432895a9162d1946ad988fd1f2e00449e992d51a1915b632b820983aa0824abe812f0b6a17443284209ab66240442388ff1f3e23f47cb85d10b6604bc51c856d22ae0ddc060820918ba500449d46f786d20b9a104c7e113ae26ec1048c268c7b004401f88030cae18f435bc5b52afa55e48b58ca88c7b56cc47e8f970c7a16cc4eb93d31915195e6b48d11166e4b5c6514651946a356a2d9c5b315e9036e3ff87fb1a2a179c1dd80db1dc22e4220dc41b083a1c1231ecb3d27a6345a319c3db208917b61d587b5214917ae4eb8ce08b67275c59e45578492007a2a2c99902d11266099812f1605120616183b90486294a214c84716c90fa64c781e886ab0d9c3a4432b8aae2662008d5a900210a5e01f81d483bf0d9c91c417984fa0a5c3f540db85ca526c0ef4093874a56d2008c17901b616cc01f85e90a8a00042f988ff1206233449b80110b9a1fec273809306564ecc38787330e6212042c28f7d06aa0ecc4d786bf08520fa21aac5f311fe1da42d9835509321b5c7fa44998bd62f3a240c5f311fe23342d981992b461afc7fa83e997ee4ea468f432b812617a406d81790a8a00fc00080110ff6139c2f98901103e211c47f88cd11fa236c2e885e70b661eac478832b07d24fbc7b584810e0e126448c8bf117ba04cc7e443e98ff629ac17293851f8e2f6432885850492568c2a5864f08de3d847b68bd11eea0c74048843705ae2e3c1a38808865717cc480881f108e) (q (ReplayFast.packedGroup 6 0x51ac4978be3022e0e449f081ad14b21b1c73d92308b3332542f48c8d0e3216647fa847b0d7e130c26293fb0a5108060c180f52b5208040d985cb179e0b4c64a86170be6325c47e8903007a405c41a891f0ba2323406987190f162e2453784910d7e028c12d8c8908f65134754491fab5203d464b8b4912fe323c646829781a60a5a100c1b303061fec8948c970b6a08045a485d12b66263447f8903191e3e7c41a87e10d7e32340698b8914de028c3c08c888403060c3fd8c970b6a06cc64685d3079e2e444c688ff00f6323c7cf8c8909b615f410048d5955606eca9248c7845e5834a9148a191e242749d94483883247f49fa870f0b36436c9d942978e32174c93588fd120621ec80b893712e613547fa82931fd21cfc269805b0d121a2c14b84831d8e23041d4891f144a1b9229ec5c3080e14f23c5c7191fe918ee2d5863a8d7313bc335c1330f6a1532329c1330f6a3ecc47e40f5830603d231dc5c3136e14f22ccc49111aa0f3a248c0d309a50cc61d48598864f124435c83ae862717a4a9341b588ce3bfa07ad5a90bd206d407a865310150c4606086d881eb17a418981b505a6202c2e685e70782034c07a92ad0146502c9d781150b0a3c5c71a84e72ade14042d6950f16a2352a07ac5e9062606d4405803f01a64ab4051940b020e17cc481893711fa405c43d8d2300e645ec4bf8a6313be15042e982d3078203a403d83110db2007c19883a901ea2fdc5b187191fea1cfc14a86bf0d0608e4acb84b081eb17cc480884702ae0ea40698d2300f623f480b887b255a01d4011823b014a0c9c512828f0b3603d452689b31032231c335433197ce1c6457d432781a64ab4052823b0be6240440f884711fe1da447e887b1a46008c1d48599144a0a3c0ab871b1a4e04a498a8f930f160722188c9df29e217342f383c109120c9c830809b072645f4a978311045a1ca45c287c112e90c9e81291551c690c4e0da85e905a6202c2e685e70782347c5f780db0be623f4541889111b62e4c18980010ba20c9c6628a6b06ce549a193c3a90f6a04cc874854d05b213b4a2043138be62a0c5c98901103e211c47e889110f645ec11d83c113be25fca788cc51a320ea47c981eb0db2030495694bd22360a3c05180a501521c3ca0593b3020e1eac0ab87d102520c9c344833083d717341e080b315ba502c083917d2a5e2ecc0ad41b58bce1fec0f5863b036a0c4c55b80da903750bc9ec43138a82179c1e085e901a60c4c172804906ce161491880db0b96543c2d680491d3a4ab40518169022a2664280809b0f7a339471a43138be6240c41a8313275e028ca9043138626036a31dc5d11a42206c06d85b517de56cc1cf88fd11fe263446d8f9f1a3256bc02493af023e1df466293d90f6a04cca1745998476174c069911b1f4e22042c788e7079d07ae2f487fb00a2277c01f8fc1036a0ca40f583138ff6563c2e985ef1202211ca7885cb22f62e445c48073014605a42cc81070782055c09290250c7645f418993bd284a08c430986e7098a1a7c843463ba8323bfa2ccc3c10eca1d743b184c3284a54bc8be823283d734845f78cc51a3208ec1cf81ea865345ec2f393af15ea1674059879f090e25f20f5c3a90faa263443e91910b321eac4ab896311424ecc43d832926dd06d63fd81eb174a206c2a080d317820c940da80490bd2161412892ad1a46028c31d82830eb63c5a31dc7650eba33943b18e491eee02444788f752a7218ec77480271ddd2f062a083730bd24ab405193af0b0a2f043b28f0097830dcc7a0481b8ba2348406d85b5288a4dd42f78107103634625d2c1eb0ba21fec5d287fb17820124ac785ef11fe3e7caa0807917212f0616887fb29e20dcc5e04ba58ba22e4c6908bef0b6a0e7cad9898d12023464423804916ca33120f5c5e90ff60f040288fc113be07ac1688373174a2f0606985f31a464ab447f807301463e7c9d78d5d2a812e965c9946519892e46069934f079d2e2606992ac9037206c4644b418812101c4be4b379aea48b460549df8782131c49589df0f8a05146c383671cad2c26122901e960f3ec40cb497f8bca4aa42ce95ad12fd194e06d855d8ca61c041fb80bd288a4dd4ac487950f360f0408a8d9d062e0c6453d85e721c2359ca7895430aba29624ddc9bb2b452bd627a811f27b24eba56ec0970136364c0b44ad3820e511255bc6f92a212ad63c487cf128a251c46d8f9f1d092a6e3e187bd0c3229fa54bc2db0736229c54b888724d92a5e3ea88a5114e226c7cf8da085ef0e743ea82f694ff130483e84072451260e4c188a694af0a8ca604a53844e0dd2528c06d029529266f28e6b02a63a424e5cad513962bf202ccf091df639fc72f8efd00b23c2a518d543131528b609281c5259d1e662a381568dfb1bf43cc95a2903b0e5440e83c8943b03044c790248b6716cc1e645eb8bd6414250dcb7f05b62e2a312c36505ca564c35192e70cde1892508c4f52c0523463f695a506851fbe3ce88d1204a4ecca1882b7210224443f7831e9313172454b836712da26243f549f78b921fac7d4879b0e6626c24e5c19f157926261df879b131126fe2f386eb0df625b44d883430fca454a4ddc6eb049d26be20f88d69347130426184090912007a468c9a30dd61bec7c589d50f2a23424d1c5c90fd64e347d4879b0e6600224cac6fb135d) (ReplayFast.packedGroup 6 0xef48e6863f8b920e441749533057a121c39989950685088617980f5044218fc0bb908b22f6100231fc2f301ea17a40c1803f0a82088406c80d7101621ac4c485e70b920ef42c2817722f6241c4d3899903d242048198105055a13b427f93b30f921eacaa1863f0fd612cc78b463f8a8217a42c28eb312e9088617980f50bd2060c405886b1312172401f8541077a40943158ebd27a2460c49787eb0df6088446887ee844317a40c1880b05e603d443583bd007e15044c490250c56460c49786570b0a08840b193192a5508862e487eb28160c842598221040e0adc3f6863e8caf0bcc07a85e90306202c43589890bce00fc2a083bd12d2409406b80d9133245ec48389a721da07a484090330f3a3acc3cd87950cae041415685851526550c27687ab12eb54a45f385f30ba2380447e496982ee00fc2a082f301ea17a40c1880b10d626241de862b230624bc18f811f007e150417980f50bd2060c405886b13120ef43159183125e0c7c98c858523b924be3cd879507660d0c7f1486b8bd2060c2f3880b05e603d4435891f06e61d2412582ad13ee1bec4d8491f81b2035c8bd95891c564204746486b85e603d40c1803f0a82409443583730e9204ec0a0824922f6007a435c5e9204a202c2e483bd10d61e7448c95ad20ce3f7c4df814f0ef121ae2f4880b0b0a40941de917b2b12042c8e5862b1d1a54aa3bcc39105d20d0c15a476f9ed2151c74946b98fda3cfc1a14657877a460c1d9831e8ca7076c34b82348ca3564caa3462b872221aa312c5e5088238a433d949c8a1313d42e19603090e2d021d7c2490db100fe0c1803e86cb0dcc835429780da22820f5c249203d00fe17980f5000200fc1de8a6322f610046dd86d881eb0a5c07a8051015207ac1d69035265d07ae40181eb075e16d4ad9850911fe0d947cf862505ca16d49d790fd01461df4ad78b89159d14262a0814d0a1218969ba80da8a1316d4ad988ff1f3e14241f28ac68a1357bc58883e5826618ca1d7c1eb0ffe4ebc0518b89168d07ae40180db0ba207ac3ec85b52b6623fc48087691f3e211c1d7850906ca189417283b50a82511405e83e52936041c4fc877d2aea1dbc7e68b07059650744c2462585ca1f6456888c90b96041c3158e9c8a13036c2e885b52b6623f446d88ff1f3e0ebc2848901108e1da4a2281070c4a51a458546258b6a2322284cad10d722b1a1d7d5ef073e0eba0f5c5410bd2161428483650ffe07ac5ad8b4f2b6623fc3b4865119be18949218ac08ca307acad988ff0ed2240c5a784ef06ca0b941da80db0a822b642e58e9d2a1e282c560862b020e4c5494a877d07da0c740d889f90d8e1ad49d1462b82d223ac311912c8a1317443ff81eb169e2c4cad984ef0ca500462478010852f2d2428482968abb16d42ea90b10bde049447f89691f3e57bcae28ce88a1303d40288803002600fc2f183b5075a175428484f50b3a4ebc08f8487284a4f649f9879f13aa065c2f983e70cee23f49a086e88a131ffcaea8013075a175406781751f2e23f49358d8d1aee035460c429781ea01440548803052d0dae1988b12852f00fc2e58013076a178c14b8ad70be63b84556836b0a122b5c2f98903106a23f480b85e901c22b3c27485d30e32548406984911fea028c720847b0d7e513214bc5e3076a1ffc009803f052e13d49d7811f0b3a4f64251950f061614261ed8efe879f57bc5604297852e0f3c30b8b44879f0e7c2e9862b075f26345a6429796b62d1c14b8b4e865314248384327a4d634a20f5c5b50b622d3a028c1eb100601441938c2b00a202a456d812f0baa28d4614432780a230bc0548adb0a820c9c61882cf1f822eea193c7ff03d70144612805101522b6c1d392af1851014605480f51006036c3ff80511f824dd4a2285d1079e041c2f788ff12021da442392e115da2324572405183d617542f4855d275e047c051832700a204bc328832906ca0ebcb03915f04721df40ce86570b6a28d463346578baa17bc51c88ff06ee21cc7cf87df04ba2f2a328c12f0ca10c9e0f58327065240d4509455d83d617542f483cf2b8a17bc19488fd1f2e0c9c028932f06ee195c4c6855d18d5195e2f4916500a115762ea82cf131a2f0a193c32712550f3e2da85b118d90ca661d8bbd059e30e20f5caed15d6185c56140f5a24602a60c1832901ea56a461280a90002174462483cf0be6240440f884711fe1da447e88db0bd2179c32b8779186615745358a8305a616145b783671e0102a662483cf0be6240442389030782004c4ef8bbf05a653c461986171416312c5b785c903d645ec53186d9003e030403492ad014602a40528169020e055c094891f292e26ec8be491f9dfa148c76a43cf802230fa194c80301ea56a461287fb189616d462085d301b60f3c47e88ff1202236c3b48847103e0ca40008779989616d42f3865718660124621898d11922b4caa446578b961ed4a3481330cd6505c7e4810709da1df462193d902d10ca662580132a9226341948c428613187418445998022322a100c77905e106ce3b28763226503d610080f52b5206ca137d1bb0c1d06ce0098b490ba2179c0d98183288a02f42e5826f0be623f480b8c95191a195c2cc426fa88a041c2e580bd03060f0413786f90ff6323464b946101a616d447f890101d21da44238b79119251a41668c8f18f6)))) (q (q (ReplayFast.packedGroup 6 0x2d605a8b088abf0abc3774529895614a22aec5c71b65155e67981228aab0e4449345438ba228d229bcac513ae2b62298c2db28a24ad228ac2f11c1513fe0cf9272895f192c3d144638dbe41d2230c39b033e49b2215caff15ee40f458044098f22423486c8514879f0eec1b1410f8eba043c07543b18b8614e429d84f9081207a21c2cbed0da62fe21b2c67b23710cae5e587ff177d0c8e3c79416863f0e3c35e431987462c4a18bc2e5267d02ee2f18e210e5e4e543b3869901750c4e0328870855311dc23a84e70b9212b4b07849f0a61079e1638a3e837f179c7c740598e9a0af201fc03f0bd2062c02c82f30a8603d20bac1e51b0d01660ba880300b105d62f4803f0315016602c80da82db0efc1a1829d27e5053e4d6855f08f102ee1df87ed0f76053a02cc2f301ea02ec2f4803f03164ebc08f83b107b20f6c0df80b322f601640ba816d036b13a42c38f4082eb007c877908b1eca05320b6c1d9010208d4329869d0ef2382c3cb90fc80b30bcc07a80bb0bd200fc0c593af023e0ec41ec83db036a06fc5a480b322f6558c2d3817521024d64886814d02da1fb418c879f080e10ac29d95250b0e14fc21a8058837f170c27a85e32c064f64243879f0f2e27541a183e6836b4ebc059917b023e24643ce95ad070a248437584b9064614ec87682e9123606fc2c3831d096102ee01f85e9233202ea0bdc5e30ae615bcb018125082e11ec98f40bb817600fc2f4818b07b20c4a05dc5e9007e062c1ec8f010bc602ec2f4803f0b96062c1ec82f301ea16240bd81b503b20abc805909b0aaa580a0dac1b50d3a4d820dac3bf0ef2460c1c989d5060e0f9a0bdc5e3017617a401f917b03160f643ff82f301ea0efc6dd817b03b20aa44cc908122b2426a0bdc5e9007e0bcc07a8dbb0b1202ec8bd818b07b20efc159839102f601cc0408999003e4a3c092853682f717a42c481b5046902ee2f4803f22f6062c1ec82f301ea02ec0bac2e51d3a41ac124884f065502ee01f85e903160f6405d8f0082db174497f85ef11fa23fc7cb8f9f063604bc18f40bb85e603d41df85e9007e062c1ec85890b0a178c0ba917b0ffe05b405d92772a4a05ec2d24175879e551a05dc5e9007e062c1ec87ff0b0a05b48bd858906ca57a417980f5077e0c5c05d81e70a7e05d21e7c46708c210ac1d9c64326e505d61ec8e3107660f648bd82f301ea16940df864f0caa05d4acc8e8d035d05d60ba86e887674b9c233842b02c656f20bad4ab014629c20b6c03f25fe17cc47e88ff1f2e3e7c18d85d5063e05b40ba83ab17ce2d84af78b8c82db03440b68b670aba2ea21b2c5e9007e0bcc07a8dbb0bc645ec2e5818b07b21ffc1df82b705661fb41c88e8d20d619444cc842506ca4bfc2f988fd11fe3e5c7cf831b063e04948f08579239e118c82d4365aa4a2aac8e78db8863f1754ae19381170d0c6e55f83cf15590c5e035834b207241aa154c2ab03b240ca10ac6d324b507ee2d1922a82f7477c9db414f871e507a08cc5570dc100fe01f80da820b3a542a38f6c81771b841c882491d1a269a01fc1050092041410a82f301ea05ec16485e70ea20b1c05d803f0a820dcc1de917b20da169c08c840103d2053c15e417b820a085417980f5007e15048bd93af063610048fb908a820b0bcc07a83bd02f6035c06c831705e603d40bd80d901ae00fc2a085e90b0a08541de81770b9645ec4cc8183134e100484081050b5640cc39782a903f62f446c38d9b063e326c37887670c8e12f218fc4db0ec212bc2f987052b3623fc4808f9f103e0c7cad88b8f17424cac5ce431f8da21bd20fdc2f301ea05ec1de80d901ae45ec2f4818320660aa410a908123061cbc20081771332041427f84ed134e05fc01f85410b0a02ec39b836503ea0c7c3fd8e2111421eac9f787c9202a1964aa18321043e0ecc3b384b92b063a547778f6d1eea37bc7b081fb1d910ece2a085e90b0a174426d84af0be6566c47e88ff1212236c7cf88af0a9a0ecc7ea932319ae4cac66943b38266330218fd17b2102266487688eb0fca0ecc34a876709b6376a0bdc03f05e603d410a831f1b7645ec2a090250ea20b1c16480bb077a05ec4c783730ff6388452b93ef057a40541c8944e863f0bcc07a803f0a82085418dd0251b7645ec2e583bd02f6263c315831f0e5e0adc0358999003e05a408085ad0c6e1d9c80487e706350c7e6dd917b0b961d3c15b806b1332007c0b481011f9d0c7634b869d032d085610a80da86330d0c27b86b88443173429895a2842b00fc2a082f301ea0ef40c18221042a035c06c8317853645ec81942158bd2195c15f81f510160ef418c920b0432089c11283170f3a56b4468811f252e0e4410a43178bd2409414b85e70b920ef42c2863f07260a749d983170fd63aec3cd43178b920c5c298940b094e128c3ca4319931240949e88ebd06321e74ad688d1124243b41c89456863340944c485e7077a17a42c28319029e18fa18cd025052e26240fa85e70b920ef48c1905507260a749d983190fd60c7c18e92f5263208743cdd27f0b5a12d425087948633172429883b32a861e6c98c831904651e6e0fa940b0636129c251821b0f2b566c7778e491eda25547bc46579016195c14d8749123d195e2e483bd204a295c32b879d123256b483388d1137e0af41b983911fbd195e8128a570bce) (q (ReplayFast.packedGroup 6 0x548421580f50d7e028c12d858908b647ca18ac901103e211c47f87690026036c2e481270bce17a4088878f163a055c3e784ed024a1eac19893b28553049c00987fb01b600442f382f300a217a42a083150b0a349c51d85f31506240c4808b95106a232c423881f08860fa401e8bf11a3210ac14282a9018203b4956807500ee028c052940b020e055ca34812b198e206440981d7117a219c1f981cd1dde14a477342a980a21fec69385f31202211c40f89031196110c681854101b6179c2f49025024a0a5c0ab8159020e01cca0582a901721a0c08587d10f6a331a215cd2717e20b4c6218ea90f16096ca9043e98ff62d4c1fb8bd50efa4acc39a8a3c8763051426380c11eb90c4605180b901660c4407543318ae615e496488150b110c9e24c800086330efc3e289291255004e4d58012821f0e9c18c40e98ba2036c2e585e911fa240446d8847103e40c43e7877d0c7616b427684f90a9a04941d881e90b0e136c8f24013ab52036c02885e901d2178c0878b23064e06fc13287ab199e004c5fc85f311fe24044438847103e28ac3e78d290efa13d42ce903109121424525432780a203a40878b2318960cc4694811105e637e42f180db0b9634842e9832711fe24043b48847103e227458e815702b62a743e7843d09da04943d58d0b2c0640942bc8489084a037a198c0db00a21a040098d210662034c3878719255a348c9d98d35014601ec3e087bb1a1618643c0410f8bc601442f485d5021e312c13286d10f563e3a087c3ad00a24abc69040e981b6172c02885e91a5e174418a8d29024e179c69080e9189617cc0df88fd12021eac46d8847103e40c43e7877d0c7616b427684f909ee19ac2a68549199e049420c87c303d2342c05c8779101503a602880db0bce34bc2e885cb0bd2348406985f311fa240c80b88db106a24dc1678d0b07f603d469a84db021e03a43708b9b01da1a7c039847300d22282167c0d30905049e028912282270ed418d8733142901460c1803f0ffe049c167801303aa17cc480884711fe3e7c47e8f970226014412182c1076a1e742da9445017a4e4c083905904f61afc64f87e126160ddc924932f063651a457743e78e1e3fa2167c1830ffe049c1f483e70b6a00fc0288803059e2b145e985d5137a034447e89032b8a3e5c41a8bcd23da1bdc5af43e9824e200c1f385b5007e014457f85d5137a571447e8903190a3e5c41a86f7170201e46db8cb087cf00fc0288803197e2c045ed85f30baa23f44818f971416284c5c186f7190d0b3e167842a824f060c09343e585d60fa21b5d41728d219ac3be81071999049e3ff81271f82275c028812702263f0412182c105e60ed41b585f3062a511405e939312022d3c083827b108e51a49858b1324920c6a1b5c5d100a2090c160811305e60ed40979445017a4e4c083905904f6574464f930b24920c6c2a18cea824f26ac1f281d50bc60dac08985cb00a2049c56c85f311fa23fc4818901202e221c49b8a0b103e2b0429b8b1314562d3c27a859d168e11ec2e987970f560f9c3879535099a2cc420b89c28f2f1f443e7868b0efa38e45984537858a1f141b48f0125323d940a388a2824f17cc47e8f97142614dc5f48a2319d60e6c2f98903106a23fc44388fd1f2e175406892af1b6e4f6c0b8838102a601dc02580a5024e0bf4180881904b61b0c7fa45378be6240c41a88fd1f2e1754028892b0dee1c3c29b8c1314522daa29bc5f3120624dc41a88ff110e0e6c505873d17524bfc06892af1b6e4f6c413838102a6096c17e43e593560dac2f98901103e211c48188cb11fa3e5c2a082f300a21e5c29b8a0b08862b0459887c9029a0f9458947c9858a0da40eb8eff154a3c023cbc12f28024b5409785d10a820144319814d0dee2ea21b5c8030f2e0dac5ad479790060dac2ea80511006360c06892af0be603a41d588fd17722f9c7cb86f68c9700748e54617a6fe075c00c431b848642ccafd40518ffe060c02840f58e325484248873d014611ec35f94ab0b59014618d805101ea044c40187970b6a280457f86170be62b1447f89011f821da44239445020e192ca0e946915f22ac45779343022e0b2c1b4801300a203d40708af7196e034c5c881dd1c6a38cc03985ff04691e8e03a80cb1a451e5e9a28b0086370c6c3cb801313ae07523cbc01303aa044c2f98901108e1e8c5769445020e5074a348ac116260da43cb47a397e6511218dc9ab06350dae949896111ce26f4a308b448637200c3d185f311fa240c7cb831b17962bb45058a1316ee30ec1b480e11d2e558218dc5f311fe3e7c47e8f971206200c9698ad914160c6c5a387970e320da41b5444380f6149c345844314f11e5e07087972ac11e8e63c8b5b075a4abc6c1479d99665564580479b9d2e1e5e06980cf168d1e562aa89e28b0714ac2c147798c32136c261474d81a228bc95a470596e62b9237ac0d31c7d052e02f814a8ddf1eac7d746e990b24b52370c0d31c6a38cc26d85868da326d466746bd85863fe2198cd21199e0cc45fc44319e2a10c476d463d8f560b6431e46b98d6a266a34bcaeb15da2a9c57146598fda15ca32bd0410dd110262dc84088923174c248465383ea2352328c5c31345192e2dc88c88c7f16e44f445a78f123fea2d1c39524d913ce30a84f28adf014461640f585e603d2100c1030401) (ReplayFast.packedGroup 6 0x247e0088c209237004460a491980222dfa484c01116e9241e0088b689207004455e490180222e2a47fc011173123f60088bb691f700445d548f980222e8a475c0111769239e0088b9e91ab00446c048d1802235fa464c0111ae5228e0088ce690e3004468e486b80222e9a42bc01118b1209e0088c6e9037004463a48158022318a3f8c011188d1fbe0088d6a8fc700446c447df802233e23d1c01116851e760088cae8f2f00445ac478b8022353a3c0c0111a991de60088d3e8def004452f46e5802234e2370c01119391b460088c4e8d8b00445fe46c38022325465d87fd197e27fc4528f97296232c232cd3c3084a11ba2f9c05d277d17a69bf85e9057e36d42e945f1931e3f922f7c6f3284d17a61db824320fe0afc9bf8a0f06861adc87781ad2c22190c9a345d58182072a01fc6f3007d174e12194211fdd174642c92b48b9335f453b41298f8a04a22dac7c129bd16c63f18170871f0fec6cc80f9207253cc5d842b9871e0ae22ccc64303e115367818efb086e3bf21aec35d1645046e08d8af90f0e2c0208dc7890235152642b877d11f64d447ac454380222fd46998d132562311a29ec099017d14de0088bf5138a34ca284c7f10f8a5152266cdef1ee23dd224cc01119261e3c692449180222fd4a7f8c92890700444e54443802245ca215c5e30cb10fce1f98bad0f122dea1f9c7870f1e2e0a1f4ca590d5e09ea1eec7431b9d0f1e008948515fa2d6481f8b38876300442b78c59186e31dc1b5c5bb07b90d7658b8b1927fa2b22198c3a306610ce60088ad516724ff45a14331873a0f1c9198591152d008600880208657004466e929117c90c6e008839d258e0f2463194b311490b1600882c4862b1b543698bec859f175c38c80d3144a25cc39e82931fd21cfca5e84d50e2e18c4372805b1246074a162c8f917c90aa6040823083cb06648a941e18d8a08f20e6c0d71b75049e6cc94591c7103a61db824320fe511405e82c12bf60c6c13d90bd03ca010454881c10c3e416412b83690fda4a6206dd5b7281502a616283692349014605e8bd50e0257ea01fc243076e41fc31682c3076e078435e40138a5a0d740cd4011807e56a400880510026049c05485e70ff6325c2da80db191a174c2f78901108e23fc7cf8e2101d200047e087c10f7644a430c898d0fbe4e34647877d13aa13d4818853c81d301440088013024e02a42f387fb192e16d464685d30bde38843d58541039a44a44c680e9191d073600880a901b621fc00941299d4e15ca009c03f2b52004c02890ac8027004402882cf15e232540e682a900a2004464685d30b920efc2f48bd5007a2f3c2f988fd120624045419017106a211c5bc8013192225fc1888169020e04a41b78157024a409418a86bf0df624ec7fa4315ac1e45d498e91a28253131c0a283b101821624076807307d1004e00880510be6240440f8847120624dc465883511fe1da447e88db191a174c0948c8f0b62004a094c5c9009631ec221836b07f63222009c5e709de19ac63d80132c1e1df47e681070252502a167c16b024d0aa602880110b31073600880a9024d04a605c82a881eb121c4ea40a58252062a025d2a902160aa406b80d90be1004e35f86fb0dd61cf438789b08023012c09380132b5203d43fd805101b625fc00085f31202207c4238903106a23f446d90170ba24aa42e285e7002240c4a0580a3055229845f38d0907f60daa008c7fb00a217a406d812917ee293468f897f0002174400885030bce0b4c62487a301a654841678d230146008c0528d0928160fec08381570256203445983f31e223c3c098c52d0a362d44ad140f580a2036c4bf80010be6240440f8847120620d447e88db0ba2179c07a90312816264405193b301d61eac06087cf204a1df4092881a81eb014406d897f000217cc480881f108e240c4658443150624dc41a88fd11b6405c2f481290ba24aa400887fb0b8a140c1e085e70fb20b4c18a80f50656274c61e83fb06d630cc154940b020e055c0ad8125026204ac03b9025018203ac0528813101a219c45981cd07e63b5c77d8f110672543c28d40f58b8a17a4a90871901ea028c24883fb281611ec69e43158be6240440f88471206232c2218a83126e20d447e889101b64aa44bf80110a0601445f78d01146631041fd8717093a1e8c66282a92816041c0ab815b024a04ac03b9025018203ac0528813101a219c46088b303a6439c1f98ed7204e3c32154c0a30166287407541298ff61c041fb80bd288a56249fd87930a6614b424384891ede06640cd831d084e4f2423a404bab520aa47e080130ff6004402885f311fe24044438769108e207c0258d2717ee04443c78a9d113a4a1c0ad95170f9e19740149002809717cc4808847120624dc41a88ff110e0144179812701b6004c3fd82a900023f0401e83c1062a0cc451d8bf11a322a0c1cd8b950622502c083815702b6545c0928073009601dc681902501824ab405283e9198e0b6c094830105fa2064361961287d31f1449581d7063251dc398823105da0c72198c5f31202207c42388ff0ed223f480b805102221e3c58e8a9d02ae056c94587cf0b36164c341812500e61eac81293b328ee030438782af09a608c45c943158be6240c49b883511fa405c7e080510002004c06d85c9024e179c17985e9062a2fc46218d190f16))) (q (ReplayFast.packedGroup 6 0x7ba025c5e701d6028ca0581cd01da01cc1de80210efa1264ad1804b03360dbc06c945f1c7e553caa1875683b7071c07580a30e6e202ca058107015a268c076807323da23fc05987f1004225d41cd825103b61a0c3a08933126a221c40f8301153a0b6c4f4804b1429076e010880b007a076c1b781d704620a8c1a4910f05364092151d477028a07920edc5e7077a4a2411982a105320a8c24a41c7816621c439b8831106620e44398847103e24f40ed870f0e2a1c449d987ab101617340e3894f0e821a243e788ff1016179c3f8802112ea1df424c87832b460984818836f0692443ca05832503ae409433393cb039e3b624a7c6bf0e725334ad1473f804225d44188887145627a439b87ab1066207c423887301661fc43e782618efa568c818940b01464f2cae6826083b721c44ac89a7024f20e449e873d0d7e1b5c4d1873f01661fc4ad1877d107224f4419881f108e20c444383bd004225d41cd95350d1a179c9c6899b11fe076c0938a1507ca27a408881570f9e295418043e5ab5a1e4c4a741279066207c418888707360b6c515941713d2049c00041db83ae076c50a8199145627a20f7c5e70efa00f41de82bb04620dbc62b898f07ca2a2a059c871004225d41cd82510e6e0a1411d837d0e32034c16989a7007a179c0f7882f106220e443d8873110e24f4512829315ce1cf439f8fe907020ea40e289a30d7e1a0c47f8a152b4608c43be8c5727920c040838111281627a405985af131e48720f7c25100421cdc438837d134e00f42e6828505a6034c38c897514de391c07591ed01da266c4d180a311fe01cc4b5887b144a0a4c1d481c5142a08c44d7831d0dd6121c0f7496b8146502c083839b110a24c439e86bf04b625aa3d7c737133613a47fb87ae93070e9411d89831c0d2b0e1b3923e957b465414044298d4610a43544ab78dfe0ff489241fd812207f46f88dca956327548d94aa586420b941b9480987762022550c6ed183d29064de899b0f161b444bb877893a31fbc53349ab8c621a443648a408fdf1fbc0c28b3b0ffa35bc4ff88a51f2e52c46ac497389ea13f409148e18f120fb61cc89ff14ca0fb445348d992ea378c4f4488387120de44e88294909b2fec6a1946f19312096a5a87d08b2f04b41e685972bad0c5e1b3831688bf08e41c4845e8faf1ffc522459fa17e2b3436a8b3c8aaf0f646e643ed8b16485a191cf5b0fb50c1e5228a2f249e15ba181c02705f90aae5348f8126b5079640593b30776008401e82af204a04940a081e505ae0a74151907f07260d0c3eb854b23ae01cc62b815902162114424884710e620d449b88a9079a26544908bdf13450796812802110164ecc398873307763eac1c98249109e0aac4c7837518ae08c42a5834303ca161478b952b0172139a157c03d2766179c1dd830702ee035c15382af20fe0e4c1af834307ca0dd42a58dea84cf4ecc2a0826700d2019c741835f0b0e0dd41fd9347063a462c23385f484cf179c2a080df114216bc2448e830a3605a2053c18b0bce099c4f49343014e1fc4a4686b705d60f9447f81e9039a01e48e5833b29dd029e43880d304ce27a443880a7134602944054267804225d46f18302814f26540c585e7064a26ac2eb837b0e3225cc4d3830311b2237480b89e9108e20e4441893104ce03b48f680eb05261c5ca05807700ea029c0e9810710ce055c095881284cf21c41dc9343014602c44c782670302030406c87f112e64d540754303934e00844ba818b04a2140c08880cd142a0ee43fd89950bce126419188e111d21da443d884d104a251ca0e815702b62a743e788ff024a1a243d586b703024ecc3f880c10e1e0a4c0e28cf1079e0b6418143238042140c4d38b530a8216140c585e712ea033450a87fb0222167c7f9889d000e000c05b85b707da502c4d188a10e020144ac48f6f135e0c742ab40cd8266033442689510645167e2778503134e00840c583b910e2175c55087f117aa1b2c4d184e70246329c2db847d1b46369447f859f109a5072550c503134e1734010897503160a142f38ff3113a16dc1f689a3017a511438084c516aa43fc244930695330ee4263914118392a4e0978902917f1fc445f88708f8f15bc3f8916b149505d61db87c702e925a60fa825105e6067c1ba8f728d8725a4361818515fd1b0e361880512d1004600894849437004450d4a9180224f524fac01113e92a0e00895ea94f300447fe4a7180224cea535c0112025299e008901a94c7004480c4a19802228624e0c0111381297e0088aa0949b00445e34a4b80222ba2522c01118ed279e00889e6947b004454c4a3b8022365251cc0111ad928d60088d56946700445334a2f802230da514c0111905288e0088cdc943b004466a4a158022332a509c01119f5280e0088d44940300446af49f980222d2a4fbc01119dd27a60088d2493c7004463449df8022362a4ebc0111a91274e0088d649397004469549c58022363a4e1c0111b2126f60088b2c9377004459c49b780222c3a4d9c01115f926c60088b1e935b00445ab49ab802229124d3c0111a65268e0088d12933700446834995802234c24c6c011140526260088bd6930b0044652497d802232d24bac011192525a60088cba92c3004465e495580222f9249dc011184524be0088ad4924f0044607492380223012490c01117e9) (q (ReplayFast.packedGroup 6 0x1b0c1ec82f302060bcc155410385de1c341e186c314760f6c0c185c7135a05940b481c10206299c47585bb1162255c7cb845922ae0c342f1892b09ea4a82177c3c314761b0c3c48e6b02220f6c3f181c10306171c53389ad020605a42dd88eb1162257440f87d30d060bbc22cc0c1019e3d9440d42ef9c8612c487742ab94761b0c3c482ab05770f6c78442ab8e1a14b4a6341c18d86234440585cb030626b41e18a3b147a041c0818169288a23ac1ec83db0146247c0e0830d0bc613d46cc91af27b21e0427486ab057641044dc41c18bb603443c4839d025e4b5455a885110aa214c3d687b11f3e20d440f87dd151e26ac3e9416590160f64a5f410380421b0c08381110fc6171c0b28a3b02061e24422816910e6221c7cf80a309fe22c448f85bb288a27420b2c0210d8604443f185c7020e01e40fa87ff281626541ba80a303160f341e085e7115620d407380c1030239e4a9f82d514ae0b5c13981931b91040e01086c302221f8c51d880b0786060c4d683d928020494097812d061a1f7c3e285e309ea03fe7b1892b1af2195a053c3911f9500564ca804b1242059400a80ff09ce029c50a85e7143e0ef401085cd2a0247ac100836f0fd61fe47a58f490b5a07b4a4987b5093232e40028f41139606043d4875e814f26540258921002a090c1de9385194e029c1ba89cb028a114486940ff97aa248200ac5e7077a2654025892102ca287c07f87530d96090c177810301f600545ea85cd2816139c0f685ad29261234309861b27662d4c1b787af2212420c22c93b882cb26540258921134e05942f3948d004225d40e080fb020651140b485ad1346028c23d82aa838326540258921134e523416c802112ea11742f381e9132a012c49089a7291a0b64010897508ba05941ce85e7077a05dca8287f90e62158c00681430282017c315820118c20afc2d6949303820db43af848d09424d922b1c70f134e265465b895b134511769a1936313d1104e161902e84130204041819b131e08220b2c5c713d2202c4d38165004225d41838de302221e444e5892b0e1a1d3c738425da5ce187a101c7890f1e36320ffc98924c226120dec111283906cea5d8180819b269c010896110160edc12e893b03660b1c0de87970e5e0f349388413115208e4125881f019a11740568a390de21b1c0df41bd9016269c12e893b105223520d9c80b0042269c12e893b12c223f40cf807906ea0f34455886f040607fc34181c50ca61d941e88a39037a06ca12ec481031503364d383cd114e21cc1ca825d033e23f48bf86bf1016269c1e688a9103e0b1c397845d0826072c50980c1056e03340e2800102664b3a22ec7670d062092219c3bd18e21b344bd40cd877a434c51682b6808b1d3c0228a450826284c3b283c3019a1eac3da8e210bc60002209d37f254a24ec0609553039601ec056878b09b628e2066c02112c20e541e18a1306de4c8ca1a88ab038a20d411a82b700e65432022c74f0eca00844b0839507860a1486788a5008a284c2cb879729e20dbc76a8da91b4e03347834045804225841ca90cf115620d44529017074a1d3c0fa873714be0f0c022892b000252443cb85e72766235c3d59513068e1f0c00d93f115461e343c180c101da01ec3c584db14722354478847d0bae480c21984cf0e361a444f08914808b00844b08395219e22ac41a82850e9e1d6c3b281f507863c0c7828f07031623540698a6f1c6203ac076878b27663cbc0398efb092a116c02243d1a70e23f41e688ab106a4cd2022c0450caa158c20983d1093e12ac26e8f01004214e422e456389be3c04010820f0a730b346ff41f3846608dc14c81f2892b08c411b83472651112634a89ea8867196c32f86611dd910167998f3b0872377a1cdc14520550c1e4ba89a713d2493c50a42a393062612144c6e10f121e2a0f7c5891ea5076e04b801e838f0c1c4f141278df62882066c289211102ce4cd86d1143a22b4473404b8042094439b80b30fe20ef402580c10bce409406684c7101600f40f287ed0692038c1ab951d0a960adc12482d7131e315c11940cd8e6e202c0108975142a0b6c02580c1204a049405987f110e20e6c128803d06de049c06680a301ca02b4a0589a3020e07340aa88451092221c49b8a0b14560bf447f89e904b6066c4bf873d279201b40f741278bce20cc093881f0e1e4ecc3d5894f0e7d0336010873706de094401e8975142a012c060902501661fc443886dd01de23fc03981c700020a5c3da80cd13d207bc15181db1ea10a8e3f687330e623d2c70981992796568a0edd02527661e547a381db1e0d07be06090250e1e132c9d987951dfa3cec79e81dba0aa277411941c78dba23fc530899b0096030481285e701661fc41de80210b6a04f40e3870f27661eeca8e85630866145412484050db1071e02580c1204a04f4530899b0e6e173450a80b30fe20ef40108975073609440e3873d126621cc4438263145608e44f48393215e25fc2be8b7d23d614e20e3c04b0182409409e802106de02cc3f883bd0d7e1b5cad189a323d60c441c98e05053a3842025c0b30fe2071c07580ad134607348f688ff014629bc4cd83bd004225d41cd82510e6e202c01e940b0bce041c02581db0d7e096cad183051116223444389371096251c485868302ae1f3c09287ab204a1fe4a3b82af0892) (ReplayFast.packedGroup 6 0xf344cd4109877e495207bc3450426141a064c7e7068a10d4ac1821313f90216042808b00c611ba061c12b05ba042427880f6802300b43f880c31496004490c858b0635030e061802d0fe229c45178789073a1f64179932327420ec44538591110e2a5ca748ad31499030e061802d0fe21a047e289e2818700b43f887890fb2209c6f189e30186202c064896312a253b486587cf0fa616ec35f87ab0f621eb442b93b319ca1d3c395881502ca28dc05e8fad22a629fa0b2c631005a1f6440587370f121fc441380c3064a279c52689690d92203c0e789150d2210d420c85870861032601693790fe1030e5178a7105b6505c44c90e8805b200c17980c3145e0ed41ed83c30fb2060c5258121104e178c01681f506e20322061c1831006030a07fce991e09030e52581650185032602887d905e62424346890506fd030e52588150bb600842b780c32a361fc2061c0ff102a292c2ed80e100421ffc1608a450b8e030c8ab8171104e049449587c50191030e010856f10a221547cf8835018647b448440ff804215bc4f180ff104e1f1c6f187d681ff278c07080210ade178c49589af0e461e3c3d3914d1c85032627a8d790af24b24368867700f61cd41a9874f1b79030e52581650186032409787c5104d0326458858b211a278c52580c3024a04bc41384f501c203249cb87f10bc60da407f40c99f2e229471287f107b60da471840c3949623843f883db06d2534a016ca45004215bc3c4839d13ce28bc0e383ab025a04842e3830d09ea16b423d802d1162162c0b989b5102a059442a87ab104227643fc402d825a0b6c1d5895712ba3e5c448888902de516c197926d0602032406187b303a200b408487248933094436a90d68583179c160836907b603841558e308583178c41388150bce292c3ff8a450ade1e24401805112124a2c9d5894484bb0b0470491190c86097222ec0cf29a511663c4879688a3505c3bf90e88407080c361443f87320e7c490438993460e544c242c5858a28a2177c903296221aa173c5a31fa62a7a155c1651496034c3d141039c6205dc73f40a582060292130c09f0725095643880d30fe1040e3fd8050814b029408180511426269c3cb802112c20b9c4e1802114260dbc4d3802112c20b6c1ca9323114e22ac44388351576277c27a8255024a40941ef80c10b8e580c04e826101b2066c2ae8a6f0f15098681280c107824504937843f14de15f43c5425585b6269c45388871576277c4548847114a22441d18faf0a4e1eac3c58ce512f107060c189b282cb033c0688814820705ac0c580a59006014605287df04aa26b409683ab02ba014408182db076a1ffc51d87d5073a059444d953b0472206c1ed91d282cb040c05287df00a21ffc51d924f0fc60e743c482db05e622144ab8301116207040b24255830601460818995014a1f7c1d195b5114a3e5c02882ab135901464ca8103014a1f7c1d195b5114e221c4528891072a0b6c1798051123e202c01e85cd06de43a451585e7138a1f8c4bf84f513a2139c2d680ad1b6236bc0488e0d113618dc12a8f4480a3265408180a50fbe0e8cada88a5112201444e2817982663f82028c80b04c2206c2f28995020602943ef83a32b6a22a442388a7110e0e5416d82f306de2aec02887e309ce05e481883e082f336bc6d885cd143e0bcc3f28793263a47ac0bc839b02d2003c15f8609210509864ca82ef04c226b2177c103014a165c3ef4261932a098417788d107820a1405287df02060b6c17980d32282024c45288a710f6221c1c493b310161f043dd95011576262c3f1949b0b8a3b121c4c285014a1f7c1d1810305e61c3c20f829505e2519a177c103014a1f7c17389c4841336a41044261932a02943ef8103123e0a1417982d306de369c41b410380421b0a052c0a50206062a0b2c5bb13a102960818261103600843618995012622a440f8847114e221c1dc8165014a1f8c55d920702220b643d581c3a942055a052c80b132a098440d80210d86024c4558835114a405c0b28681138a23442eb81c3014a2744273952115123d04051870f28164ecc29689932b45070e130881b11a2034c405899500421b0c04988ab106a059448f82d31c8e38c43f78177038509860b28261028a114426342618306059440585cd04c201443658ca709ce23ac03c8ddf04cf4f246cd42618306202c01086c3132a179c0b2891f03ca1eac00d83cd0efa1e3c45388a92b461f8c43988470d7e0982104cda70e2505960b2899502071ffc08141658786062c1e18165204a0084361880b06ea099c35b81d701ae0364157803d0f560cf48878c9b0536152c118801b18ae021c3c782090fc5099e2f380210d86059440d83cd074a229445388a910f6221c40f82670fc62aec90383890c79099e1e688a5202e0f0c0b2880b204a03042f3802107761a0400081c30fde099c37e88d10bae480c38793b310120cf4a4d426782ca00841e1880b03861fbc1e688ab106a206c48f8e4711a1070e1e186810002173481285e725520294ad681c305a626bca0182670f5625b47f8801a85570e9c9dd88d082cb0cec1a4812507860084361839506ea0aac0a2816513590aae1e180210d8600048b589ad02764ecc1e183bb07260aac65381e4855708e4387881b079a0e94452887b052a034c468416594ca176c46841038042))))) (q (q (q (ReplayFast.packedGroup 6 0x844144878b07b6014424c86c5017a044ca22817b1256071c8d891470cf21682108c3d90165071e3e285e30166051c962806f07b23d8a0e1c803016505ee473808b2a7d02ce0598d01133606d42e585df264e1ff4685817b0ff220043d58d090c0a071c5f5839f06fa30f40e18d050b6a24ac3dd817310fa340c0c2857b09ea167458a84871c3e275405192d114fd070e059899b0ffa342c2ef932702f6200468481c717d61b541cf87f90f56070c6808185162a4b5485388510b1a49ea0e3c0b31a02266c2ef932702f6200468481b50c0a1fe42e58185017a511458a84bf0c0612247bc8719187a52343bb81c716921e5409780dd00ca3a520e3c5b5125617220bdc1c30166266c3fe8d0b0bbe34040da85cb0e1e20043f68d090c0a25645f58185017a511458a84bf0c06176c23d85ab09a605ec46e86e91691070e0598d01133603440e141b58422071c05981b510023422108c189038f06d402880b31006266a0dac1b50166266c39b84eb0d8106d60c481b48387061458a41b581661cdc67f87fd1a16061458a815d0b761f542e084e51a0203442ed847d0bbe06d40e1900b0b5a13b42e7883b10b2255c79693ba8387177c03480650c06070c0ea812f1d29070e2ed815d0aea15c43e284ed02e617442e741b58c0639220d0c4f52329066676991aa826b0e9438c82cf01a6220c87440b3816606140da8199074a06841e688a5114e22a480b8f9f108e04d419782111662070c9ba8af3038e22c42c7831b164d04d61e688a51f2e09ac0da819907864f4c00083cd114a21ec7cb83a50166033c12c816f02e604943e2892b0aea441c3878135052a08e474e870d0bfa3952135c6030165070e0d08b3105822b2a0ccc1990166070c0c28ae0838702cc0cc81c30ffa314a0e1c19906a506860cc80b304d602cc40081c3016606140d041c38166070c3fe8d5084d72004628421196623f7459441c3900202ca0d0cb2f12ee35020ccc1c3034206641d38fdd105234ec0cc83a70342070c059933d114e3e7c43988290fb2200412883bf072e350477186d5109a04b417b8172838706640d080b30ffa20a46a14199834202cc4008199165e0efc1cb81b516621b541e688a5114e236c4398f9f28de4cac3f090cb15e62ca42c5858d0efa0bdc53981730cd62caa0dac7fd016506860cc80b3036a06841868aca836b066405988010ffa523416c81c3036a35444ff88a51f2e52c46a041b581661ff410883cd114a3e5c0da4211874e0e6431083cb114a229c7cb8887296234dca4680b3077e177c12183c3288a02f410893f31b3a4f4c6be85b50001084608382d904221e2464c4211a99632620e1cb2f16620e641e688a7110e3e7c5538b25288a02f4083932b16524ebc92b41b5a962350a0d0c7fd17fd06660c280b384d627d40d0817305b60e8c1e18021072a4c8c45288a711522244443881f21d22aec4eb8a030bc6531405985b5036a1eac0df93b31c4234b439884e9033208420dac2db21d2275c7d78125204a036406b819b0f9e1df41f08288816727d40d0817305b60e8c1e18021072a4c8c452889121d2275c13594c50ef2229c4438abb140622a440f884710f61b44a7880d3036a1eac3dd87c11f5e02cc092902521d61f4400d86830efa0a241198c35007906d62e393b307be1c3c092911b0d8a320472741a187860dfc0d087fb036a09943408a40836b27d41ca83c3004206843fd82890002524400d89bd0f560ec20d0c3c3101601441bf850307760f0c01089f504d606d4083940b0316179c3408ddd0b0e3c047a6808d0d1a070c00d8f530f5614740d08f3504a209cc84c8eb48387041ca05877d05f6568c9908eb4836b09ac1e688a9108e229c443837f13ea070c3e281b483870eec1e181c305b2062ca6585e70d021df46ee85870a91070e1dd81c286ff0eec01089f514060dfc1e688a71152221c423881f04d62aec3c781570f9e0b6473a426b8786062c1e1802106de0ed4340858904d50ed61e18021076a1fec02883cd1152207c4558937114e21cc452901710f61f641b7832506ea07d437083950002103c0d086b70da20e94167877883434ecc38783c30ff60f3445386e10002030c2c388a510f6179c1dd8ddd064a1bdc362803d03ca1b4416983a5047628347918f2b1d520a4406580c50cba06843e6440f8f561ef43e1910f0f9e08e43be95a3186a1afc4b686c504c602b437243b587860dbc370878b05123f14501868112920ec62c3800110164ecc0df8ce50ef23a7c36880d31d06250471a437f8dc204445014353ac3a3132197cb310c422c9218dc0d320ee22ac49b8835114a405c43d83a50c420df438c80ed052a1c5c26881cb00ee08fc41592e4861b0e9c1cc83cb114a3e5ca588bfa85ef0b94a1693ae85833e7c36a948f0b722ca42c8887307320e9411d926305ee028c9d78af2838f0e94579961f0f12163c2c5801b288a041c593879901a6133a0d2c1a5288905ce0b98cc1100a28720b9ca1d02e60b0466b81c7160a0c344ff4173874e05ca186c8a51f2e4eec66842c18ffa28720e3c185143905ce0c28b0482cb1044aef840e819303241a281650bc601aca788329020205220b2c0c90bc616d44368f1681ef0f641a2836e8193409c3f380f708ee03241a28165030a05320b2c9d7068a287409281c50f6a0cd444a88a907b2) (q (ReplayFast.packedGroup 6 0x1ff45a741a588fa2d341e688a71f3e229480b81a513f21ff45a784a906fa2be4202946f11622c2c5688a0f167e1c1425b8ae486fb27e43fe8b4f095211f45a683cd114e3e7c43981a506fa0eec1b382e509762b4405a8ac3017a2664302875f03ba017c1ac44bb87321b5454a9554880b0e8c5a7847d169a0f34453888715f2046ca6494e915a62b421bec40506fa2c2a202c4a913f21ff45a7847d169a0f344538f9f07861df486586bf0daa2b44a228a770c0a525c3828e3e86fb0df425d8ad086fb27e43fe8b4f08fa2d341e688a511b60f8c2c5858d0cd626042028b3f13f21ff45a7847d169a0f8c2c683cd114a236c2c5866b1302229c7cf86d521960e8c25488ab126e22440d2837d0e821cf4572868308321f2c38783bf07c213642bf91051e2e1fd47058f410c9a413a25dc4a913f2069405e81a90c0618146b887051c9112de2c7858b253512a606089f90ffa2d3c23e8b4d079a22ac49b8835114a405c0d28b3f01c203b4039807b09b212a415f8ad10daa0f8c3a0858f0b161a0c2678603082e0b02254c6031e2d06960d2847d900227e20d2c9f90ffa11f458d8ab900f212a45688b4d169e0e641e688a711523e7c4239281034a2cd2254c47d16362ae45a683cd141622aa23ec18913f111e62c382c088ef10647ba4473a56e0f32223c6d32421111620d8419157d10f63b78f5e886b10d434843f1886a0fc221dc435117510e621a90c6884310d421040b3888a02ca21bc43d016510c621d80b2885b10e40594429886e02ca211c6870165106e34780b288331a2c059440f872a3f42074d17701d10dfe15f837e8253178c094438d8c4a492a1b8c38d06e108562dd8214881b1d0c2cc440b859a17ba202c62309e50fbe2b4877487c3178c2da43cb8ffa00821dad1d11cf50ec61db892883271fec0c9437f877e157a0f6c70103d90dc67d5862a86a7027443b432f89aa1654268432b858209642bf857b08190c6e82485ac862718141604071862601c45574313819e03445b8407b80f602ca186c32b14250bde9fc836e859f1dec3df8771254e122475342798cfe01bc4b3420784f21c1a102d041088e475410382051dfd0b26059837501161012144c05f1cf2470c9b241879cd23a2a0bfc4290285053e33f867304b1050e2668479016504f620c80b2805b00b452240bb82fe02cc26d88030bce38849f78737014a1f64010911706de073409e800307fe47942d58a4f017504f60bf80b309b6200c2f38e2127de1cdc05287d90042445c1b7813d0e5e050c812814f27920c4c3b19192829f05fc05988030e6e02943ec85e700420dbc71093ef222e01640e68143204a172c00f80f902d1050e0e680d9080202ec1fd84f9149d02ee2c28a911ea501662f3817f0166136c02c84b90176050c710875514b5050e05d8059097212a425d86f10dce05fc05984db0286268471041438c061a4c396875d1c4204f42d6867d04b20adc019840109f2161205dc0590de21b9c2f2918680b3016409e805902fe02cc21184250bca136c7109395271a1eec05d85650c121d8c8d7814e827b179c4788e2080b301640c3817f0166136c09e88010ec60a248c9413d9002061c02c817f0166136c39b80a500421f641b881630bce1cbc710938d0ece4fbc88b85cb1e121a4c4d0863b152104661de89391b7d01660c382cf02fe02e405986930e6e0ef41648939028604f431391a10232092402c42c981660b242f281e909fa15c42bf857d014a00843ec837102c61c345488a48859f05fc05982c90bca136c16082591552129c25b9155250a07a2164c5e5077a00cc8e58de70301061e0bf80b309b64e520bfc80102fe200c010836e82ff05fc1648efe82ff05fc16482ce82ff10d40c380d902fe1d841648e211f12021c01c854c85930b2421a81871c520bdc2f285b485930b1c1648373086a022c18642f78eca0b2416384350116061c06c842d06e60bda186c76505ef1d8c6ef940d1e75061e401818706de092e0c28020830f061c17b830d0e76179c3979025147e388415b824b27de244477f85cb1342128c0b4430d886a022c1b982ce85ef061c21a82c701160dcc21a807b1bc2161c26e8dde830f0ef40c382c705920dcc869813d028610d4163808b0b5e1d943af4187877a434c09e81430bca10d42f581870b9607342d7801f1dfe1d843ad8e21271a27540b4840b2362271a0c3c18710060dba0c3c3bd21a6050c21a85eb0042061c17b87e70e960ada17bc4dd0c06560a0c3c3bd21a6050c21a818700421374043852f042600e415b87450981061e17b837306e2061c01042f7886a022c167c07b1b9901fe03f80b2858311dcac180b2852355744d142898066379c9eb41bf930a1e244a481be84d716b404e818084b311cc53a80b28423566c05941d387de02ca0e3c5510b26153a0e1c78f09de229c45488870ed2207c18285130a2253442db9304836b2314495417b813a2e5a029c23b0f1212743e987cf0cba1eac3d6860f276646ec38782912236014c0e941738836205c26b871d11bd02ce05981890166060c0da89bd13ea00840e1805102f605cc3ff878b05120e743bc8531256a041c42894451f3e51bc362417b842206d405981830386014401089bd0ffe1e2c14483db09321b1405e94450226041c36883ad02f654f45a4417b816606d40e187ff0042) (ReplayFast.packedGroup 6 0x211c07780a3037a23242e38169020e50720f3c4db09be0084011820b048a23e442b81e700f2034ca3e42458046137c010820b048a01e448c8909074a1fec81f88fc848b008c26f826d048a3732136c02309be082c2299553048a3bf4265874f1e0d09160108374841723fc010897500f2082c12a87f101da20bc7cb8891117e26c426a87650f56289c50a87bd0f860dd426e8aa322563732105c0210eca062c1ba80f7877a23fc03c8dcd04161204121936d072603dc93b420b92ea23fc49081bb2b95079e4c2809310ad064651c8e4711a9059e4918989127629342dd962082571fec2a1402f9146288ca44895480471d943ad874f100600bc34f81f509be136c39b8023014a1f6421f853700420dbc7818f071e0a0f3424f818b114e0a1418683a529e23e7c10482db03fd008e401802f09b6137c0118021008b1fec29b80cd04ca449c1e68001114e52447cf833903fe51d40df402389be200c017869f09b6008c1b3874f03ea1fec49585370002449ca488045079a0f1c45288a7115221ec4488f9f103e07fca3a94711466248c42b86db0d920e9402940239006137c3b2875b0e9e00bc34f81f509b61cdc6d48f031b4e3c1c782865b0d5a18c421a8917122a24943fd892b093e1c7c29b800101a60e94718802124de500c25880e1224e0f340e59553003e040c452802300ea023c0958191102500be40184df0042137c39b84cd02ce120405287d9048600bc05184d503ce523428280c124fa15740e5830682cf00bc05880b7099a136c34f816302ce179c1e084d5041609148fb898f2a0a547418d826d2a2613dc2684245899a135401780b1059a1a7c81280df00ce0204258823104da443c17b420b805e02dc26682cd0d3e137c3fd84d515221c34784836f069209c4887402f805e102c26682cd0d3e1d3c3ad820b04fe091c12282830336020450394f10f090a0e1668be3024643fca019024805f00bc23482cd0eb60a0c10f8f0084170ef49798243059a10ccafa402f899a137c0178737014a102c16682a8805f1334166802f018206bc3a7820b06dd00be3ec84df0816136c26682cd0d3e07d426a911709ba55a4154845b089e1d6c1b78efb1dfa3c147028e5f1e063c242498239005d13760929513020513563a793b285531d3c3ad82a888270ef420944d1859a43d439d89ec899b137c0c544ab920e23f447c93fd10d50aa613f8247140d09c61dc827104da12ac0ee82a8895743cc6eb8942802300442b7449f8cb618c43909069086910c60108a2882030404a7943f9876e090c9ac43c98c0a050a1e1c13d1bd904160828f7c8427025410980de8683058c0c342e78116377a109c05901b905ee1de85e1280d03de019803729d503c62de84f5241205ec2d6402d805a15ba027c0630c1100a62ee859c802f3aa400b809108d20f0c0148eb10c0600841a08231046e494c1a3836e8053180c00b809108d2370422d8ea300520f0c7558635089e3a94027865f004203c424784391166431421085471cee0d0407b8ea081e3180c00b809108d2370401080f108b63a8c2278ea507863aac1098e2701ca37f40b18e5902a63a8473b8239231e044448c80f781ee08c211cc6350cbe404448b85590869084e00b809108d237041e18eab08b63a8c2278ea5009e197c1098e770a8e0b9c2108dfd118240448c792df0a063ab43e585771d5d084e750860302ee4532078c017012211a47ff401787863aac00b8dc108623a941e4801707863aac6e08091086e3a8c2188ea501e2127c25583d702a63964300858281e30f0c75580171b8210dc75188b50471005e7508091002e3a6c10991ce802f0f0c75584cd002e39dc2b08ea50852134200bc0912bce005c75190d51d5e0244266857b01e23ac42ad95bf09c503c61e187cb1d55005e26683c31d5602442148ea501e2018c758852f1bfa579c281857b005618d420c841b00a2005c3ad88671d5a404424983f889a325c475144cda3ce02421e4d0531ced0f0e75083c3226237021e1c09108ce01ea1a0d1c11d410b9e0b1823982a639620cec34122f904d6266813509a2288c01083a307321f643ea83c3130a1e2416d83c927420b9c45288a70b220674448889b1f3e08e4a3886bf04fa202c0c582cd19ca0b0c47c87ab144e215a268c135099a09be192839914660f0c2688857074a433c45288a7115622a443d90171f3e20d4423881f2322280451a83a101a613544dd88f914f61a044c280012c3e3eec3c485d70b1e1f3c3e987ab0f621eb431893b30e1e0a4c14a84d71cb6090413744d58b8e034c03c941d1b2e039a268c3c30fb2202c2408a35074226ea09ac4cd147213440108985078617341e688a5114e2244443813514460e8c16d8abb21d228044e984f50316178c010836f00a20f042738a350c0e135477f8393057e215c8a0871905e2107c7a34135899a28e42688051078600841e688ab126e229c44388a51122405c43d85cd130a0eeca6285e709ce28d426a86b710ae0e9409a871901a6274c44186811576280226ac02111f20dd40c9924489a31fec51c44cd924613340c28acc899f1a143d887d0899b0e8460044bb9cfa3a1c1468e1c896f3a2c79e85471ea912a67f3936c88fb050c0218186810b02140a1440593f206944028b1a86fb10643a041a588fa2d341e688a71f3e27e40d28b35154e))) (q (ReplayFast.packedGroup 6 0x3f491b89cd05a20ef482c829b030103f61fd83ff024603f40a24153830600bc0a980cd09820dd49cf41538306054406682d7139905460668185005e060c05e8151098238b437c880a82a300bc06680db288a02f410783ff07f643fc83c80fd02a221fc37c89f1280606ca0a8c02f017a172c0c19365028b129407bc5e70b59036e0c1807b011603dc066c183019a01ec04580db06ea373206dc765030a13a4066c185004600bc0c180cd2b12202a066c1850306008c405802303060b5c0c28051005e172c934801709220f3445388ab106a24dc2f383c103260dd448c89071b52369c06690251cfe0304aa980eb02a6028c12d82531e02397c8ba873d2512097c25086eb0df61c3c3c783a30a3620244fb40cd805e172c0bb80cd01720c4484f84b31e0216b4ad185190441033606d81ae805f092c0c1802f019a131c0a2892b0f8a0dd492040f786ea377a066c185030603dc03c8375019a066404585871bc103360c18375030a03dc03c802f130a268c09a8251033e05446e68dc305a200f4066415181ee06144c28183026a067c12889a306ea00bc9e4815103763a843ac82d1281603360df80cc833306140c180f706ea0664011807903ce377c9e486091dfe1d7420541e79bbe4f248e3419980f2060c40585cd0326081c1338dcc832701e4aa983cd08e6030445480a3204a211ca058125020e42a208cc395073a269a07bc183030a23fc5a483cd114e1da447c8919082606140c180f70bce23fc1e688ab126e23e40288a8106ea229c7cf8aa711fa22a4423802f11f6046477f8f0109d6473c2ff845b089e37347818efb1dfa01dc11c843a8233060c16b82d50d96210207bc18501ee1fec47e40f7830a23e448c818311fe16ec1e68fb9116100be0c1818503261cdc052802f11fe246447c836b120100be0c2819303060db403c820b05ce03dc1b68079041600bc39b80a51bbe4f04ab9801081ef060c0c281e713460db40c9807901ee00bc4c283cd114e221c16d83890e6e029408c8923033e118417e877d0f22041c1c38a008233079c1de80f70bca01e40c9818306da094416182430332373408c807d226d079e0c2818306da064c03c80f7005e1cdc05283bd041601e43ea8eff1b5e377c161843f042e05441d193231c1a229445580ad112220d44c480ed05b6030444d90d3024a1d4422f402f84161cdc0528a231dfe377c0f3802f0586234c4aa82c510f2552a0f3c8a3145e44ac37a40f7830a01e40c98737014a1f640c1836d1692082c07b81e714e206f445588350452228c9d68a2e8453082c03c81331bbe141c74441e7942a09540998e3f02ee3a2207bc20b0e6e02940c181e701ee0b0c10b41e7879a229c45488cd108e2d94017c737014a079c017419383060db40c2819300f208a42738eff1bbe081c2838a42845306140c1836d032601e42f284e71dfe377c16b820705aa01f4aa9847304860ef406080a30726060417895b705121854311940b0e05064e028818311fe246447c890114360f341d188a5114e1884448888711fa1734a7a82d705aa0ef42f3819309ce43a455d8f43000223ec7a0857d1505085e49084910521081e00a82d483a3193c10341998afe04d202bc4f50331011e27886470d3a011c8208217076610b2023c4f10766190c7a284f10766191c34e82290d36015c39182850fda13c41d986450d3a18440fa95b920a241742a080471dbe074443488f31e923a247a586690ed60cb43dc41d183a219a47a5405789e20ecc322869d0c2218bc27c8e2920ba3d2476f8f471c7e3a24356828d00ae3d044718f4a89f30ecc323869d04533bfc114842d9e663cec2168dde89e7007486141a58f363bc47ee890d034913be7b08def085a3db21ebccb90a350ece113822b0c8e1a742788f0f1e2e3744277892d1d02054c73085fb07ae191c113822b0d3a13c478b8f0f1ba213bc4968e8102a60ecc73044f18d3a1a6c8d343d78c26184478b8dd1085a3c4cadc90512bc20f5a277cdd1085a3c4a272c7892191138e3018f2489bf4b6490c88a50b164e6226ec4351ab61b5c60943e38b720f8a266c143099a130226dcaa506e913467998ddf086e3d0a266c88f0d662672255d4e527a5127e92d8fa50e81121635291350581120674f91b30ff1114e2ee853f1022567221ac6d50da63002219c9d11b061b7c608426184c216b2209c5b71fe5102ea528e0c87cb1d3c49543d1a71a0f921e3c13d0b0e3db21e2c07b02b10cc63c4833086731264028430d87b21262183c7b5090a2264a0b42f787b23dca07fc6d301fe3c22177c62300aa526a14bc29711da2282154ca9b1c3501363c485d709aa008c3d5813d009a1f3c2c6955a83d71e249e383cc810713642c083fb027211bc0a18063010616bc00f90b9013a07aa141d38d017a29dc55b86c684ff121c4ce427184860edc7e18bc884db115c22a8dc8848b170c287420b8046138a0c8ca45032224ea0f3c2c31dfd04d609a89a281270b0480689128047200c26f80230416024c3b281e70e9e1d6c1e68fef114a22ac0518f97106a072c07780c100f2104c17741e789be136c011820b0eca008439b83cd114e3e7c3fd84ab03ce248c4c494751275079e1e88a63130a1e244b440938eca024a0ded5b5078a0e644b040938046137c010820b03ce1e7440a886b012601e445588a9106a) (q (ReplayFast.packedGroup 6 0x24c02487fb00220e940de88ab106a229443d80c1005e07d43408b49028a02ac0868a0d04761c3c356828f2766063c073825100220e940de88a9103e22ac41a88a71f3e2294448887b03221b6c02981fe81cf030404b802f0d022a6c14b9403014616bc07393c900f61a7c8c9410d8156025c04980490ff600440608145074a06f4454881f114e3e7c44388a5202e21ec3408b49026a0e540618127052e04c44e0893b124e22c43c485d70b1e006c3e987ab0f5a18c49d9870f052a220c26b8241047e0c0420e810d02e504c604b8681169200bc1668a37017a161c54d8130824f02ac35f8097012601243fd80c1028a1a04017816702ee0b3478b81cb1dfe049c2c3413581561afc04b809300921fec00880c1028a0e940de88ab106a1a045a4802f13120b3414b879d02ee0f1ca908eff024f371405183b48157025c04980490ff600440608145074a06f44538f9f0d0200bc0558127291e51c42dd8989026a0b3451b85871e2d049e04b809300921fec00883a5037a229480b8681169200bc49d82cd11aa175c093813515121c3c78d89872765049e39b8a6b146e161c79240ab812e1cdc0248a0d25d21c3c05180ad27662a6c1518a628023004452240938126409409d8141024a179c4d780970d020a5c028802f101602ac02583cd1152211c1e28127255216bc4c7940b203e1224083824d27f6146c0aa831d00e612b2093c097012601442f389af0156012c1e688a9108e0b4c812812500920ee42738eff02b20ceca89807307264ecc89e885c8157025c4059025027605043408297005e07d41dc832504a24d0c3578a59091632dc0a8839306a20c7409a84e706763bfc79d8edf1c1a3d0c0a980911cb602ac0c64093812e1a0414b8b490b8e00bc2f3940324de049c0bb880b0dfa024c0c981992b460fac9e4819f1d063c5cab486c709ce1484664419f812e171c34085e70716149495d94451972181c27393b3221e3bfa0ccc0970bce05dc3408b4913261bb438081d127663a0c1eb940a8327024c93794030bce26bc01783b907d2064c51893468127025c37e83b90d0249bc2f3802f02ee05444d7829702a6064c13b89930dda1c04a0593b313e60c742738cb906be146c04941938772025c340926f0bce00bc0bb8151135e171cad190f32792064c29685252576511465c860709ce4ecc88790828327064c05e816309ce39ba0c9d40b154214cc18e85f282a709d4139821b043a568ca0585330a5a11d2098c1771d05049e04b82d300a2012c93780c10bce26bc34082971692012401783b9101600f40bb83cd115620d40a880ed01d601cc051940b024e04c40a941279d063c5c3e1849509ce049ca19831c82a7025c1e688ab106a05dc937940301821a0414b8b490bce0ee40758eff1e263a04051854728163c848b0851b067a568c04e86b32a1e12320a8c2970bce37742748e5d08f10516011807b2aa5042e2978996812f00bc04b86b7009a00840c1880b02161fb415784c703c9042e0268183012e005402883cd1152207c4558937106a229c439880b0b9a008401786b70886075c9d987ab021605140a981511309054e026818300a2202c2e68097002a0f34454881f276600bc0eb80210d6e110c4538873115620d449b87ab0216051490387ab140205463e7896d258105165738a8517bd042e4c492071235025e2f3804d00a20084017809704a2042c5a981450e1e4ecc495880913261614317854b035a54a40a882251e9e1ce47a64151864a05447a68ecb1be60d1c7798665004d054619287390cb63d3c7668df5068e009c77a4145828a025c085804d00a200845a9818304a2179c01783b9064a054c0a893b3125620242c2862f0a9606b47a88f271f0a3b3c1a391a91dee0cdc6fb41538b9a0944ad183f7051604d44998935127a1da442388af079a27a408885b702ae26a409284ed04d607b20a8c04d012e042c0108b5318e5051604b810b009a01440108b53030625d41e688ab126e05143878c73051505162f393b311ae1eac3e184c90035042e026889e812f01340c1880b00420ee40a9940b028a0e4c04b810a828b054ca058183009a008401e82d3005e0bac0a8814527661cd495995db2b464f242d795f082a7060c0268021007a0b4c01783b92356042c82c83930246315c0a2815118364eca0a8c7c5067a549a0a2c5cd10c2568c35886b3276624ac93f80f682171ae4127404b8096248207ec395108a211c44388a913f5036e03d823d16ba10e2059c50b01650136401818b1006008406d87fb15221c340268265098e0f943e2892b15320304672870f01fa042c4f48975022239c2085c10b1f8a33d42b7410b93c60e945069233123616eca22826e81fb25844ef81111cc9013601087fb0e1a2a4401785851ea601344b089df022239cc0b18f291c320b343ae821912763e1c12d8ed0809b179c01080fd009a25f47ee9391074a1eac710856e809b200c0008de301fa00843fd870d15221614464804d1ef503f6010880311b2000206dc737014a1f64010880306de2a4438681ef00463d22066cec3008e24fa02cc261063500be0c28021030600bc0c28151028a0b5c3fd82d101fa036c066805904ca00bc02c80b9030a1d8c08582971bce464a0a2c183019a273207ec02f0b9605a401780db02a60fec1ff90ff0246054406685cb0306) (ReplayFast.packedGroup 6 0x3734784801301fe26ea009d4450912004a008c7ff07b61e5c028892b0e1e0f640088499125e256c78489bb061251140b185a08013060c003c051101600842f1818b07820114017836f03ea001c4bf8087002a0f845ea83cd007a22ac41a89370622502c04980090a120e4c9d9931d0e1e0a2a004c1cd005e0f0414d829d21a61b649d9800918ae0432049d40b091e00847508eff09d214a477d883f117a218c98491750fca2d44394408790160084022836f005e0f042f194f1010e00f4169822f045a50ac6ee40878782450402294f112fe00bc010944507ee02f43808b53024641e4959905718ae3dbc39a823327661eec18e4007831601141e08021006e001c8a08eff05a6021c04993c9175e311452c93b307be0e4c20f839a8127377c03d809312723d04841857d0245024e8698c810ebd021e9378c57016e1d7a003c037005e173402283c10bc600841f08eff057e021c002800718ae024c07b8059195a1232049c2bf007a13ec85785150532152c11940878782178c04384fd215e10041d740878b9a0f0407b805916fa14f4a05402d82d6062c00e83d907a60f6c08987ff0306024c043812d005a029c051874d0bc60144010879d11aa0b6c9b187891192126427a89270486524c88640a78126021c09687ff02260f6c01083d9030641346e686330f3a235402f82db26c640e49f188c8805b0f64010802d019e18cc4a58e30812700743ff83d90042044c495870f002200b406780931ec607141498881104603b2049c3ad019e0494998816e802324ac1ec802107b6060c42795650fd20d0c0498351028e3eac8fb900b217a3bfc1ed801123c600dc02385cb07fa231c26240938f8a00841ed929900223bfa043c01d0ffe178c1ec83d300a200841ed81831452284c3c4849912aa021c09280a70486523416c936313ee02a4055809308323d0a054c5e31af214242ae40a788ba28ba043c113114603442ed817110aa20d46db401d8ffe060c00e814d03aa04bc319401d82560f641ed81130ffe007409880a92532029c3f6896e803b04840c1801d00be021c0a582eb02560f641e9805100420f6c08987ff2aca03a409881d72306213c1ad831d118e43dc2349528826307542ec8021026103a609587ff03aa1764010811301d204c6504802c82571ffc0ea812f0306048403e814b0c6504861ec83db1b9a044e1ed81890262044c09580210242060c0a680111e2d04ae098818302560534090412b86d2044c78040e981d217a2090c6330226062409880790ffe07540c18a79026a2a4a089c189026201e43ff81d50306044c090812b152604bc010836907b61e5c49781c10f12200c19c412b8226062403c8145004204aa0a2c63307b604840c48131030657941b4807b1c621f24155412b900604aa090c183031204c40a68a790c65044e1ec81210596062409885850a0601ec03c80730306051422d844f08ce08dc0d681510c2e3c0c77d8efd231e08e405e80e10225054653c814d1cfd05161658efe82430624098802100f21ffc0ea8183120624640908901028300443604131826205042be807a8283062401087ff0e1a2a441ec82ba8127024c274413b80d2402a09ac369298d04c61ec94c6822701cc0d740378416139a008c7ff030600dc481809302560f6c1ec84e7017a044c22e8010825701443ff88fd12321e241ed830d120d00de1ed812b0ffe04c41ec953f238600dc93b95e923960fe47188ed506be004414687ed1e0d04c609587ff03060f6409a876110ca04c47848459038104d61ec85a5239e3c02098c25d0d52004423580cf03ee4b6c718412b8256024c028868d00f24974354846b0aad04ae3ff818303821e5c241878905ed03d663881d9003d027684d80f50ad5025604e80952045049e35480471fed038e300825881b310ac49540d7898607ec26092a7090e243cace40aba302011c354409787564e3a049c80102d6200c0c54053937601145114049949628bc022c183012e00bc02480530d6e024c022802f00a6075c35b809700920ee400a880b079a00f445588350156035c06c9025131e315c07140d98182036445c40e3a76600bc0eb83b9204a0af41a480e3021b152c0f940d781ae504a055c097005e014c35b86810fda0792049c0931016014c2f38097137e0f44b07409380a6073404b85c7005e1cbc16392a5286225bc0cd839102d205dc90d85ae80a7025c0498053204a050409d80ab0b5e04341548650821b409404b868100461d9426a858706923c02055c053204a04ec0a08125012e012404987fb00221a040178297041604341a4835701560e940de88a9108e0f140ac869f00e6096477f8539046504369d980932822339404b820b0d020a5c02990250276050409280490ff6171c05583cd1152211c0ac807310ba3c5c12c88c50a2e03da055c5c712ea09544d3812b0f1238fc72493430d5e52a47284053812e012404987fb0d022d24060805312ea269c3c480ab134616ec458895712ba21c480b881f0bae33da055c09701261a045a48053052e21c405580230b0e01ec87583c28157025c93794030d020a5c04985c7005e179c1dc80ab2822386c9d9872b0e4e039c8a982ed0ee2027406f898f03ba0d8a073ca7f032e16bc20393c904b102ae04980530ff6269c04b804912ea1e243d587cf129a20d40734053812e)))) (q (q (ReplayFast.packedGroup 6 0xde7eb8f628053090c90a8fee8017001c1ba83b704860af493b803701f243fc0058257091200a201bc007076e0d7c1ac82eb04e2008c1b2802d0d5200be3018313000d00b658680068047001c2ee857b01e10036003801d06ea090c1db907f030a058c010800d06be1fb49b88375000e180c8378f4080431af431686f32be9003600390ff2b6e00741ba83b700421aa400686010a561342006c00721fe03e4adb818502c6090c011910b14a2095c00682c104220af446185f70a3d008600390ff01f256dc0b183b704861604011825700420af2011c0070b8217744b98ced15790086003818514a2181442d401d8312001a00ac6a9008e1a82008c143238a3752004c20f13de050a003c0071006062c003804500420dbc008804d0b8e00542c3807b0012378200ac007008a00841b780110046005400e8ce51dfd007601780452a0a3dac00e948d00590076a82802f0782007434f8023059a37143d290f4803b05dc9e883c10bce093ca8e4015800e01342e3804500420f042f39025002a09ac04d8201072500560038021008a0dbc017801d0bce005471080de802b001c017869f004601342e3804500420dbc0088f6b002a00dc1668dc502d2141499090f4806f0084003804500220dbc017801d01be00b602293ef1ed6008c39b80a50fb24e5405d870a803b1a7c01193c900d2019c25882330a72096200ac023005e0f0408b811d24fa10049cf83931b8a093a008c021008a0dbc0038737014a1f6402684f50bca00442be83c10b8e005481283df04d6371c2ae80690335005627a85e50b8e16b41e0802302ee143404f8eff2a3a3392008c007009a13d42f28021008a0dbc2e385ad00f600440b1808d0882005449c92c50f821eec0168e37003900b631b802f090e084c2518449001e039a00ec0371bbd005604c83c1204a1b64a1480b91cd900461e08007009a13d42f28021008a0dbc2e385ad0022005408e801d0ebe1b642448036803b0054003804d023a045c00883c109ea1794010804506de171c2d6802f12720e3420092c52a021f043dd839300b21aec6c29424802b001c9f1804c8023001c02685c700134f240854007801246b401680090042001c5a48051002226c400a8975008a1fc450a83a929e20b6c01e836f003a12741838893112e1df417c89372b460a2c1049499281500f60038b49001200444d88045142a04cc01080150fe20ea44ba8051009600b408c89a7007a51144d1403da6b6256c4ab870f11221bbc9d9401180120044405401380f603ba008c0110126004c01680452816028c1de83cd115620d44528891000e2d242f3803d02f201244aa91f1010d0126022803d02220f344528891000e2d244538873115624dc0bc89f7005a502c051804927661eac00d877d05f64254ad1404980a21c3c4c88e2f144500f6016940b01460f34454884702ae04942ea9024802700240c540118012062c02280210012001c5a4802d079a229404980530022004c1b78a71072a2244453944505a600f400b80a729e2397c6d48da702063b5417a82868023014c049800900a200b40038b490266012403b80110316285c022944512a901de0928009031600b481280c12816028c0e5405380a200241e688ab106a229c7cf802d000e2d2403b81250266014c55380112816062c05193eb01d50046008879680ef0f340038b4901262294448807702f2014a03bc00900ee01140c54077879a024c4528891000e2d2403b80a782f2012203bc009101601441e688a508fe229c0038b49018622a440f88ab126e20d4016940b0146072c07780c5019601dc0538a19102e20642678a81150e237c3d687ce814f3e6496787b7051a0724367873c8127014401083cd1152207c42388ab126e229c7cf88a5112200b40038b4913662634022843102660e8c049856f014e51144c28aa708fe2584a0580a302b243a4a349417099e2a040e5807500ee03cc3b688df018a205a053c021012601441e6804508620e8c452887b131215bc05380d30f39029e512879c812700840038b4900120f344528045086204cc0438443050a22a4423802f03ea236c448802d0f3a202c1d181332816028c3da815921d251a40e592cb038e01dc07980c70a45021e0178045005a001ca2282bf291a00dc740893906e100b6004818b020e0024010800716920114016897508620f34454884728d100b60b1802f03ea00840048045020e001c5a48051010e286450a83cd072a229c4558873110e1da40618937012601d403b802d13ee0dbc2c28e0f15761e3c9f4889d03860e0440e85b7200a096c06d402d80a200b481280870012011450a8107079a22a44238093115624dc4538887114a405c43d83950182179c81888a314e228bc38c8a251f220cbc39e88830526197c3188302812700240228a15005a290a043c107003b001c5a4801d28d100b6092810702ae00760108009008a001c5a48843108e224445483cd002a25d450a849d0fe1004e004880a802301145094009800e00740038183001229e43ff8021169207043cb89b70f6a2ad42eb87a28013001c08983db00120da46e68f010b0e11a477f400980420502003c021005a002400381c10ffe1e5c1ce8789002600444db4013801200b400387ff0f2e178c0e0924f080a171c50883d902260f6c3cb878900a21264497879700a2) (q (ReplayFast.packedGroup 6 0x9cc04f400b805e022403f81f50116002a044c1f50ce21a9c324800d01121d8c0a24089885e41046f4407f83ea4674006807f03ea022432a820f0aa646d49d7408983ea018c82081fc80ff07d4031800d00fe3742008c1f50021018e031808882ab18240a14017802e0bfc6e6412188e213ba067c0cf0241054eab480c91e0105460068f16829f003477f41458ce20052036c06d0581050631193dc827f18540dc413d89ba10ca09dc15707023f6209acce31fba33aa07dc08d01f5044e073811282631e3c3c48d7682573cc47ee840480e3450c038412380ee409a079c61901e5048659980d315c5046602084c2822f347c69086d517dd00fe169803e82270234005410d907e401c0d3410b85ae279416a4109982630345f78f31159d040e1fe809e82030dd46c38372807f00fc79140ff8d2e2b7a07dc09300d606aa07cc13d1ed903de02888088053014401440f3832e18b418f40f18fda4a9a067c0d1019e3152023c1b1008e08ca074c0411fd9037e04980de81cf024c00a81270ee5031627a80c481c7024caa240df80d6068206ec0510ff102567b08f6d08523dd2003c095000d035e06b800681b7133400340cb89c6001a063c17b000d020e0418006818b425c00340c384f2001a05dc88f000d02e65398006816f2adc00340a9a20e001a053c3f5000d0296ae08006813f4494003409ba046001a049c5dd000d02362bd8006810f160400340778afe001a035c5bd000d01a6403800680cf200400340598bc2001a02ac185000d014e26c800680a317e4003404d8b82001a020c5bf000d00fe78884371ba500f60848006806f001c2ef892b28c62022014c3bf0155003e00385bf0cda462c2fa873480132724003400581f2067401d81da8007001c2e081850486007400280090006003c6cd80292b825114a2186af0bda001c8d0836d029a18441a08601029e10442c084148053001c00780030012001400e818522160dd401780290a7e00da014c0070486003c002834d005e002400e8375030a000c8858001204e12da007c00700522d5400e8009000a078c1b6806b00de003c0018037139e160401e40378002010425b4029800e0014030806b003a00240f1836d2b82180c1a04003800e0024002801d0b82000cae09445288657a4014803703c601ac1b683410afe18040b282c8806f001c01486af027e13f48d084530c2219cc300832a805314fc037813e8007001c0028029000601bc0358b5512e615ecace4029800e00dc2ee8009000a1abc01f80291d7e426a014c009048600a408e8c9e807f090c33e834d234100de07d948c8013001c4008007000a075c0c283bf291a08041a580092b8200dc2aa803f206e180c025403f800e177ca494037800e177ca49909a8013001c004948d077e177c3fe800503b20afc0eb824320b249f435785d321350026003948d0bbe00140eb837f288a49f484d4005800a00741b7802f00120b0c7804009800e00dc002801d06de00bc01f8243030a0efc2ef948d009a061c006800920b249f402a9137213618740b1828118c2434423e805109090136100814d2a0a4bf481d4037800e001400e836f005e00fc12181850b820afc01b9445030e05341df8d7b06a60aca01bc00d000a00741b7803f006e013434f82bf008e31c40b18fef00a3001c2e08021005e058c0028243077e52341779059263a1c0c09183fb0a1d0136002801d06de00fc15f8243228e0efc15a404b800e17742e0959d027616b2024cb170da62c82022c6211665010693e948c807f00bc0038005003a170401f80450002010415f836d00fa366c0318ec1096d010600380050486061402083bf095101060038243030a01247f78875008101260248005004200740258d71017a10349b5404b800e012400e80450002001401f804b20861fb430281048097001c10f804918e200740228001000a00fc12181850102427402082b1210a2ebc25b4049800e31c40228243030a0adc43a95c104f6087c11185f9000e017406e91ab2296402c2e0851f0b5a148453683650a9101160038005007e06142e085dd008a00d44b985710ae6018c6cd82bf0fda16b480582b6808b001c002803f0486570402282bf0c12018cace83bf215d011600395c1030a21d41218041877e0aca01fc007030a424c0a6810129e60afc2ee80f9210a5704a4982b6807b18041644037857e08d2010c7fd000d001600387fd000e0edc00e8243030a170400295c1288a510c05885e906ea008435e82c3007e0f74159827d1bce03742f8820f068201a40714021800e0014a22801d0bd20dd4ae080b10b82510c0108ea71ec500860038005030a00742e09443288a17a41ba948d04860edc010835f005e061c93b87ed057900be30180068043001c17585df239629441a7909b0c0a180c399885b002a0b0200cc47504210036302800680170f24003400584860edc83f80050bd24dfc47a8342800b001c12183b720fe0c9400e818504a20dd400580050006047405b8041006a010c0108281001a1bfc06e8019057900363868375223e444c6e483f31dca3ae479c8de51eae1984320400b84e2001c00e8375001a21fc05e800b00520a9c01b8185022e00f41af95b714a200b4354802f000d00f600380bd10fe090c1db907f003a19d43fb8d7d26ca29fc14189ef041e180404584810421) (ReplayFast.packedGroup 6 0x24e1fd819b20a20c24847408b81a6554a044c02f1bdd01fe28f8414801f014c007407d89ea023403d841901f6039c6f94071879a22ac45488cb108e207c03d841902b602cc3e9406f810e4c4202cc0671a3d00ee41680ae8073022c01c822b22ba3c0201cc00d005e025200bd2d9074e2812007c1f5000a04fc30a800f0072005c01d91c500e207d477f8b6d06e500ee12c812302fd005e01c800f03ea001409f801706ea0dcc1a282e9068e00ec1d8804e8077001401bc41f006d00e600781f5000a0b5416b829f05324fcc001400f83ea001409f800f05aa0b5c01c807f041e0ba4a464039848607d43a48dc8806f014446b400f805e003c00281f5027e54941b986230c3a00e420f80368073090c3a4400f800a18540fa817f027e47140fe400583ea0014007802f003a019c037805302420b0432383ff10b61a8c973803900763efc02c807d238a562a03ec37300824dc403883b9270a4f84080407181c202f442e406f801a003c01780050582019c8fa405983ea0dd44b281f6809f0144ac0403b83ea00e41b9837503ea472201cc00f00f2014c6ef4035805e3d02007c00f03ea00e4895902503ea01bc0458005239639e41ff809f017616ac01a8077001211bc3378071222500d60fa806f0116003c01c91cb07fe39e405d8487013e0014283802f08de462c3218a06801f019c0fa8035011600e40378005001e00bc23783fb007601f40a58501008207d45a4801d05aa3a0c02787f327fd013e03490f6807707d401c8c65005e44ac8518e34801f07d40458039006a003c0fa846d00761834002805907b207d416a804e80b300d400781f508da00ec3068005096e2d2201dc1f50c95003e236803903ea1194037800f0c22191432186490206571c6f38163003a059c26d8f00806b07d40378005006a119402c808b00e200ec3218103200239e48a4403b8076183473c860b017501c6349869902a5016601a81f5225d00d60fa803500ee022a01ac1f5011600740fa806f007200148068059006a0b5416891cb0df207ec8a44035800a07d4037846f07fa40348e585751f4600140fa806f201a57a401c912b08de471401a4059800a07d4037846f201a00e46f381632bd251148e282d1006b01c40fc4033806a0ffc019900d23ca315ca22827f098100e6017803903ea01bc7a0403983ea00e41ea805900c7019c16b405983ea01bc01c802f07aa022c00282c300c601641de80930186060406380c90111030e037808b1226379c0bb900d016e23da049c3bd00de0b0c1ea807d0116024c4898de704ae0a8480680b70c1a0402049c3bd00b20b0c1ea808b0302031c2838345011302dc1a1810a80c707d401c83d50112018c045806f0006511405e95b7016e05540ba837281135424489406383ea00e403e814b005e0f540028063054a411c3f6810080c701bc1ea800105860944045848f00c6119403f837306ea02441db82f3021a042c8df843c80c701bc1ea808b201a459c0b3403980c600e40fa808b2bd249dc1fe8a7c80c707d403791b7000a018c017846e80c701bc232806280df014c045406380c20d0c03182b7134a19cc1db82b880c7379c05d85ab090e065c337808b08da00245a4900f1d05018632184c11bce182403082b70116017c32184bd08da03c43f6804f9d062d2201dc60d0ae900462ba8000801700340904007800e3e72002c00b00760ff40fa800500ce004404480530082013c0cb8155090e130c35a81f500c6169416b801700de0cfc29f406f83ea018c0b9404f801600ec0fa8063000a019c00880890cfe37240b781f50076018c005800500ce0044044867f1b9219dc30d83fd00a2013a034c051096900ee0fa800b000a019c0088089007619dc33d867f00d22aac1ed803d05a901a60fa809b0b52121c30883d9009f20241b9403b8016001404d809f03ea019c00880891afa276c01d804f08ae09b40b78172809f026c2448053008207d432c90a115560f642a283748077026c0fa90270a7e01dc523892b0fda1522008c6710896444c04f400583ea013c005806f02d200ec05e808900a607d400882d1005e050c1fd83fd094e03cc33d867f084e01a46e487a106e60dd41db8101000a136a008c02f00de00ec05e800b00a607d40a183fd09721d9c31691ef002101be0058089017a00ec0b4817103ea0b5c0378077204e3752037c00b00a600ec04480bd02d205c40a184a7229e07d416b8017008205cc061902700de19fc8f7906501264a140f490ef1b7505ce0fa82d71ba905c60fa8053089a115c019808482d307d4027816882df0f546ea4169807602242d2403b8016014c360803a82a701040a9403b8016112c33880bd0112014c02081f50076054e0cb85f50dce1a8a01dc455089610bc02981f50c8a190c34c84bd200200ec16b81f702c6136a01dc489085e07d4813853f025200ec16b815282cf0b541df810a8127024c2128f8c82ab01040cb8d7d21c902260fa81550016059c04481f5240251148e2416580a203a20aac1f50016059c0298155084e00bc8e1814282ab002c0fa805302ce05940cb864f013e00bc32c815482cb01040b2416780a60104338844b0c92065c0b2c4870bea4be405d408983ea42d4017800b00a601040fa8143040a0ff41ff820f238a54948da928303f645c491b8cc9032e109c2a2407f84ea))) (q (q (ReplayFast.packedGroup 6 0x5e00e806100a201641d383991e623f7496c800102de229c466817908f6005c0018093023e4dd49d780a1018a028c2dd8496802f01641d380511fba05bc1cc92d9114a3e5c798800109ea02340b581c5002e025c09280d903390186028801d00c2090c0498003291a0efc9f9875300e20e9c255862100020f842e480a1874e3f746a98cd9017204b43be83ec80e3090c00193f300a21f640b580711a1a028460382bf03524cb4058910d0d5e103407a93590461028602885bb0da633145c9868d088e483c498877d0f0e3e5c68c830f01720002038c0cb01e5018600e805102d601c403080a11de23314096809710a221544298f9f126e211c44a80b51f7a511205acd0d0da64a042dd87410fb60de4aab40a180e201440b584ab13fe188400088a51f2e0284067809719b10286038816b01c21f64a2280b50142069403e808d09ea066c09f8425229102861cc87d9012e137c09a811f18fd018600e807100a201847cb88a513fe0074038806110aa20d44288f9f02d603840288ef10142003405e80ed00e600bc7ed40a19a1a47b436985bb26b62e4c3ed8c8d03521df41b3907280e30e9c1d68c4080c300dc1dd816b01c20074028932f000224ac38781ef00c202540388077083202ac0c64071925607bc3ec81e9001a01c204acef10202033a038c0e11c923ddc36980ce80c31f1449583bb017a00bc0068155037219dc16080a10aea25c404a405182d6008400e8d2109560004038807700a2038487d806080a3008400e8d2102ce0f344558937114a22441d380511826090c049948d077e33ac16c812d23a60ccc15f87ab17520f9c01e4061879a22ac41a955301d601cc051800d1fb50146010801d1a42059c1cb8629114e22ac4669491000201445058ba904a23484038807701ca05dc006811d07f63664041816300c10476128813d033e356c7a280ad03290396006814f018604f40cf8f1a818713d403b8e391b32059408e8129292d03061fd8e391b32050c0b181bb013d014600e8d21072e5244000807100ee059c31488a9108e22ac49b88a710e622944488f9704a201440f3819f039a00145d4815102ee0efc0988ceb025a025c0ac80c101ca098c39e870f0245014600e8d21072e5244000807100ee054400e8d21072e5244000807100ee094409e80531aee18a44548847114e221c4528f9702f605dc0988ceb025a025c515815902ae03946598073020e3d0474a8e15044e413c10c80c300a2522a098c07100a601dc086870d196604c47bd41e7801a3dda038c16700e201f46bb41b180f6056a0c6c1b11c95062e8be80a482a74214a3640fb81f6054a085c19f01f6042a0a9c17303ce062a03fc001001a01fa080c39912b503e61fd809e80ff01ec2a0810101f1010e03b80c91e2e058c0218fdb009616ac03f86470c9a4bc48824105879a229c7cf80a32b4e072c15f80cf154e1e6a008c1050021050e02684870319030e029806d02860b041ff856702ca007a036c05f00d902be0a9809300c5019e03380c280a30144057400f80ce003a03ec06700f90516033814481bf019c06f40e780ce039a07fc06701fd005603380148093019c024409d80a20272055c06700a202aa0f9c067182d07c6033820283df019c39141ed80a2181a0f4c06703e1079e033846283cb014419441e380ce0144aa3403780ce00da0eec067223d076e0288d7883ab019c78c41d180a23ed20e6c067123907260288c02838f014425f41c580ce31920e1c05122a107060338051232906fe02893d8837b019c7db41bb80ce217a0dcc0512a8506ce02894148363019c27041af80a24b220d6c0671d3106ae0338eb2834f01442b941a180ce1cd20cfc0670e1106760338be68333019c5ad419380ce2baa0c8c0671641063e03386c2831b01442d6418b80ce2fda0c4c06715ad05de03382d282e7019c4e8411380ce34d2059c051016503ee36b8384819702f40c1407f80a201fa04dc06705a6032a049cfc3000500967c180250f963e1a030c09f04fe026a00cc053010205ec03081728017019c0498177003256e400540e980ce024e27a80fb022500fe028840709ea167407d80e9235e121c16093af15623ed4049401980ce014400c803f077e12020bbd0430071049e0338126828f019c05e93af048a000c18481410e6904667d1927e81f3003407c40bb801a00bc7ba40a180a2019c3e2814700ee010402980211256182c94280bb023205dc0509100828f01dc0a394ae830f01dc3e2818723ee52bc877418780a201dc0208021125654240708187059e0d0a0c3c05307fa02dc00380da827f014c09f41858bb616c20c1cc07000504fe09f814c8067014c01940d78082035a086c3b70219037e04680de822f019c08b413d80ce04f20c0c067088905fe043874682f7019c850409588de0252014c067005105e60358a108273021c09c417780a647920afc08702bd05d60338b4482e7019c351417180ce2afa0b7c0671ae905a60338c1082cf019c6c140c5811a03120a9c06705a9052e0358534827f021c1c7413b80ce2cda091c38308bd04860178150821b075c1aa836705ca3b4c9328ea68217003470b4103aa7a04bc1bb813a8203410c6f740f3800a2e4a078c0c9023e0dbc0068f408193003473740c7801a3dd2061c225222102ce80585ac815f0134abf84a70ee1) (ReplayFast.packedGroup 6 0x2c5c202878700921b8c4af88cf12ba207c00885b90646496420c87ab0012041c05280a3042a2c62004c00516461e1c02486e312be233c4ae88e5162e01342dc8fcd0a222d242cd84ed00ee126c00481a706ba028c21281ed014a3a7481c4011800a00dc02a840500421c3408d801116462bc458b80490b720e74088863f0812378c191887d1606074c5a486830f5601dc012835d03ba000c8bc892a8023001401885b700ae066458083cd0222004402d4037800a008402a80370236123c20280390063001401881991f8a063a018c005079a16cc02d88a7115221cc44387691f3e211c40f932b0fa6267c58086850d12044444e8abb072a0c140ad82dd05be20fc0188075116622f4406880f10c607840d14039800a008402a803702361c342028b2315e206442dc8de309ca2d2420c805300ee3dea01bc04722f602f4a228115005e003401c80b7006e010406583bf14ee00f40f18085023201a2020c05501c200fc7ed8f17044a0dca01ec065007900de05e80b7288a04548bd82e501263a741238a5901ee1b1c01b81a113e619b403683ce807300140068021288a02f40208055080a00e40e3817500de16ac244812900fd011e0028055080a00848bd802f008e01bc01c803f06e6014c0208121004605dc112822707fa0b040b681b3094a441201cc07b002e0514ac8803900a1011e017805500420174023807b001a37ba023c02100aa00bc02e8053001e017c1b38071008e458a038c1d702ee3c5a02fc00500aa10140108171155a2acc1f18ac0808f3a741b3804706c21b1c1f7814280bb0b948bd8e9d00ba017c8e5836700e20d848ac87c5221501c68b38f0080bb0174090406f800a06640c8919f033901760bb831700c5016e03d801700a245b401f405981a600aa02bd37b2655012e78b8023015d00fe0068034802303f420788a902ae23a409293e900222d2201dc05300dd008e7a0904f1e2d005600280150ce6049c066807b00a200a49d9804f22ba038456f84f3064e12ea008c077103e239428884ed2906069a002c01102d6008caf2800501a200ae017800d1c91008e5a4812f005e003474a4011803a001406885db02ba150400880230a0605e401f847b02e600ac0ce83ab216e04b442a88531f2e216498f8821108e2254452841709a60f1405386630f5626d419a8333031e016c1bc82e305c20f2c21093231182044c0b085ce8057023400280d10f8a24ac0e180a70e1e049420b818480470034011802f011d008e008800d004205ac0708023005624ac97882ad1d3a07c43868f1e805705f40b580e1003a067449c812d1d120dbc01780c922fa0a6c78b4023802200340be802102d6038400e88751f3a0924011819d127204b4744818b06dd008e0b580e110ea3f9c0c1804d00ba02cc7ce883d030e015c086819f031e07c43868e711efe04440f94011804600340158021002100ae017802a802301c400e8077007600440cf8f7701f60162008c04d00ee001400e80d100961fb4044861303de07240018093036e392403b816b2a1251b49788011084a0fa2025c07702d624ac04780e1210a5424a36803d0096159475b887503063f9a047c00501a2392201dc04d00ee001400e80d1007602f405b8fa30112465c0be8e4881130014068816b00ca038472440659c76000a01dc07700760014068816b1c924bc478b403b80ee01c400280d102d624ac01d8ccf025a39240a98e94807724ac03b8071000a03442ed803b17e2331c06a86d5216e512c70f8c4310aa01cc05183e1007a24dc06d87bb0e820ff40cb8683013a12b49c6403b925601dc00280d102d61e1c7248f7b1e2e3de4070908528da06ac03180e3271a0c74881402b800a0344724847702fa02aa011c07d011a05e400280d10056100c0068e4902d642148058065004500ae01f807d09ea02340bc8503029603140b1811f00e2001400e80d1004200340d68141281e12346fd8e4d1c8a023c01584930c720fc468b88b70daa00ea01fc08d02f2122401f83fb1c7236640b1819b023e027caf681d0807f008427a808d01d2039c01f40718742001202cc3151a2d01460068088802f106405d400b833e3dda002c01d002e01443ec800502d2016431493872bfa0e9c7ee88a702e600040b78f9f09ea023403080e7001600fe006803e800b005c0288005086a01c41d383990c422a347dd94911fba35546a98c55194205e41df93af01721e7c05088c517b20372038c005002e01443ec8bef1a1a23bc93080ad12a6042c20c895712be0e0c0b18f97106a233c99780ef14d20004039859500ee539c0644005802e01443ec8097000a13d4060807c800b025c03880510fb2005c08b8bef169200340028c8d2b9e1e2408184190136041c051817e800b01443ec8017022e2fbc08f93af0146026c3be81bf09da13dc09b8005198a077c5c9409b873e1f7489089570706536a04bc01700e201443ec811702d634643c3809701c205dc778809b035638f204bc051002e2fbc1cf8d192322257c49b87d9022e21f43d59021007901c600b805102d60e9c1cc92d91fba229c4558f9f126e01c40958c0b0276000477194c90b165204092812d1956317c67182e5063101c63ec806106fa1b5403e810880c31f6402983fb010e01840b1811f048a06f404f4061810e0fec029815f0a7640043be86bf2195)) (q (ReplayFast.packedGroup 5 0x24006800f15660fec0298087004500360028b1907f604e40298087000e10bc019802b1eda3bc426583bf1b763de40dc801f028e0062005c00100f600140c8801700a200a441e8ef10055000e002800103220024001807d002a005a001c005001200041ae8b19000a2c8c58b85bb009206441bd8adf00060efc3a993af01461abc24f86830d1a2acc04082bf03b24fda000c00900024ebc051811f00220f34455883500b6021c07780730192002c09c8d9914a200b2005c0090022016c0438001023e4ebc05183cd115620d407780730192002c74e800d036a05e2006c0090022016c043856d04d20542005c00100124ebc008805b010e00841e688a71f3e054401f837300ce089c078803b029a44ec0bc80b901be0264462830b017e4414a46800c8003004c000836f007d00060008011079a22a440f84cf0012016c0438021114e3e7c192800b001a00d40a8837514a60834033821902ee031c7778051012209443448026801b001402980ff01c20e9402c8005008a2d1a005c00d000a000c008800900b6021c010801b0b3e002a00dc08707f6012a009c0050022002402d808700420f34455893700d613d400987c51256029c3878677035e0684001873d0b3e014c0618f4080270024008805b0042004c006800500060dbc27a808700d6053c031801b0382167c7a2401b827e38e40418d4703b5004e1b7800909ea004402d808700420f344538f9f03ca0034009813f02be38e40718163095e035a009c00501fe038471f8edf0f360a3404a4011804200140048199002205cc00d93af26ea028c1e688a711563e7c41a80610025006e002801102e60664004818f0f1200940c483cd0662229c454819d1f3e211c86086db0d92018403d83c5003607ac09287ab0836060421180a9006200040c987ad0a8e013c0eb81cf0e6644d40178eea806300140458174804b1e2405e9445020e03f42d381b10d7e03e2008c00503324e1c2dd81890022063c001878903aa48ca008c00503324e1c0c485bb0012047c008819d07464e84b02877d114a22a405c8891108e207c000845116ca06a40b84011800a00249d7811f03324e1c0c485bb05ca0f344538f9f29da1df4190923907762972004c00500420154202803700220024012819902e601bc7ee938705ca0754a468188804b00141e6805b114a229c45588a911223e7c41a881f265604840128107014a00fc05181cb01de01cc03c8ac106ce0864589810f08a22d2403b80c90f3604140a482bf1bb1009600283cd1152211c02d941d02ae056c560812500e600fc1b38b1302662d2400680770086008a004c00500aa06440108b23006e) (ReplayFast.packedGroup 1 0x1d00aa008400280090006002c00083fb00a6021c0c8800d00763dd4003868d00562acc0418ef0801b0014000800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44655 : (runProg 6 (evenMask 217) (s44655,get4 s44655 0) p44655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h44 h60 h64 h72 h76 h78 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s44655 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u127 Z3298 127) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4447,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1752,(R Z5473 u103 103),Z1752,Z1752⟩,⟨(R u80 Z2479 80),(R Z6959 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z177,Z3542,Z177,Z177⟩,⟨(R Z1146 u94 94),(R Z4643 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1880 45),Z5592,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2626,(R (R Z7335 u24 24) u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1330 u28 28),Z5245,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2133,(R Z5709 u103 103),Z2133,Z2133⟩,⟨Z2780,(R (R (R Z7636 u24 24) u28 28) u44 44),Z2780,Z2780⟩⟩,⟨⟨(R Z776 u77 77),Z4216,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1473 29),Z5348,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,(R Z5830 u103 103),Z2279,Z2279⟩,⟨(R u60 Z2949 60),(R Z7810 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨Z1030,Z4498,Z1030,Z1030⟩,⟨Z1789,Z5499,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z7059,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3596,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1180,Z4701,Z1180,Z1180⟩,⟨Z1953,(R Z5617 u103 103),Z1953,Z1953⟩,⟨(R Z2675 u124 124),(R (R Z7501 u24 24) u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z505,Z3813,Z505,Z505⟩,⟨(R Z1358 u94 94),Z5264,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2172,(R Z5730 u103 103),Z2172,Z2172⟩,⟨(R Z2809 u63 63),(R (R Z7665 u24 24) u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z900,Z4246,Z900,Z900⟩,⟨Z1553,Z5380,Z1553,Z1553⟩,⟨(R u109 Z2313 109),(R Z6185 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),Z4529,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5534 u103 103),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2532 49),(R (R Z7121 u28 28) u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1229,Z5206,Z1229,Z1229⟩,⟨Z1973,Z5653,Z1973,Z1973⟩,⟨Z2736,(R Z7540 u40 40),Z2736,Z2736⟩⟩,⟨⟨Z555,Z3855,Z555,Z555⟩,⟨Z1392,(R Z5286 u103 103),Z1392,Z1392⟩,⟨Z2189,(R Z5764 u103 103),Z2189,Z2189⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z7705 u28 28) u40 40) u44 44),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z933,Z4349,Z933,Z933⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5422,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6794 u24 24),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),Z4571,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,(R Z5560 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R Z7230 u24 24) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3707,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1266 29),Z5225,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2077 u103 103),Z5678,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2755,(R (R Z7581 u28 28) u44 44),Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3878,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1411,Z5315,Z1411,Z1411⟩,⟨Z2224,Z5798,Z2224,Z2224⟩,⟨(R u128 Z2883 128),(R (R Z7741 u40 40) u44 44),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z972,(R Z4392 u103 103),Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z6832 u28 28) u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3305 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z4452,Z1018,Z1018⟩,⟨Z1756,Z5479,Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R (R Z6975 u24 24) u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3566,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1161,Z4656,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5598,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2639 60),(R (R Z7345 u28 28) u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u12 Z462 12),Z3764,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1336,(R Z5250 u103 103),Z1336,Z1336⟩,⟨Z2154,Z5713,Z2154,Z2154⟩,⟨Z2784,(R (R Z7640 u24 24) u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4224 u103 103),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1477 29),Z5357,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5843,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z2959 60),(R Z7825 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3370,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z4515,Z1034,Z1034⟩,⟨Z1811,(R Z5513 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2518 113),(R Z7087 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3616,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1186,Z4714,Z1186,Z1186⟩,⟨Z1960,Z5623,Z1960,Z1960⟩,⟨(R Z2679 u124 124),(R (R Z7505 u24 24) u44 44),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z515 12),Z3821,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1375,Z5270,Z1375,Z1375⟩,⟨Z2176,Z5736,Z2176,Z2176⟩,⟨Z2817,(R (R Z7670 u24 24) u44 44),Z2817,Z2817⟩⟩,⟨⟨Z920,Z4271,Z920,Z920⟩,⟨(R u29 Z1564 29),(R Z5395 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R (R Z6451 u24 24) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z5538,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R (R Z7145 u40 40) u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3654,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1236,Z5211,Z1236,Z1236⟩,⟨Z1989,Z5657,Z1989,Z1989⟩,⟨Z2743,(R Z7544 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R Z559 u76 76),Z3860,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨(R Z2210 u44 44),Z5774,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2870,(R (R Z7709 u28 28) u40 40),Z2870,Z2870⟩⟩,⟨⟨Z953,Z4356,Z953,Z953⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5427,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),(R Z6807 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1124,Z4603,Z1124,Z1124⟩,⟨Z1862,Z5567,Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z7241 u28 28) u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3715,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5683 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2764,(R Z7597 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4191,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1444,Z5322,Z1444,Z1444⟩,⟨Z2231,Z5805,Z2231,Z2231⟩,⟨Z2893,(R Z7752 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z982,Z4402,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5452,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z6841 u44 44),Z2435,Z2435⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4471,Z1022,Z1022⟩,⟨Z1761,(R Z5484 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2506 113),(R Z6988 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),Z4676,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5602,Z1930,Z1930⟩,⟨Z2651,(R Z7350 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z475 12),Z3773,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1343,Z5254,Z1343,Z1343⟩,⟨(R Z2159 u44 44),Z5719,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2790,(R (R Z7645 u24 24) u44 44),Z2790,Z2790⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4231,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z5855,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z4520,Z1038,Z1038⟩,⟨Z1815,Z5519,Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R (R Z7107 u24 24) u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3620,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1194,Z5195,Z1194,Z1194⟩,⟨Z1964,(R Z5628 u103 103),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7510 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3826,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1382 u28 28),Z5275,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2180,Z5743,Z2180,Z2180⟩,⟨(R u127 Z2828 127),(R Z7688 u28 28),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z924,Z4306,Z924,Z924⟩,⟨(R u93 Z1581 93),Z5404,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),(R (R Z6503 u28 28) u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z4545,Z1095,Z1095⟩,⟨Z1850,Z5547,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z7149 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3677,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1248 u72 72),Z5215,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2000 u40 40),(R Z5664 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2747,(R Z7549 u44 44),Z2747,Z2747⟩⟩,⟨⟨(R Z563 u76 76),Z3864,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R Z2214 u44 44),Z5784,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z2875 128),(R (R Z7714 u28 28) u44 44),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z959,Z4376,Z959,Z959⟩,⟨(R u128 Z1639 128),Z5434,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2383 45),(R (R Z6821 u24 24) u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨Z139,Z3527,Z139,Z139⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨Z1866,Z5573,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z7269 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z5236,Z1304,Z1304⟩,⟨(R u45 Z2096 45),Z5689,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2772,(R Z7606 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R Z746 u16 16),Z4200,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5332 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2237,(R Z5817 u103 103),Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R Z7776 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z986,Z4415,Z986,Z986⟩,⟨Z1733,Z5457,Z1733,Z1733⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6857 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,Z4493,Z1026,Z1026⟩,⟨Z1770,Z5492,Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R Z7019 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1175,Z4693,Z1175,Z1175⟩,⟨(R Z1947 u40 40),(R Z5609 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2666,Z7390,Z2666,Z2666⟩⟩,⟨⟨Z495,Z3795,Z495,Z495⟩,⟨Z1353,(R Z5260 u103 103),Z1353,Z1353⟩,⟨Z2165,(R Z5725 u103 103),Z2165,Z2165⟩,⟨Z2797,(R (R Z7661 u24 24) u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4238,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),(R Z5997 u40 40),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z4524 u103 103),Z1042,Z1042⟩,⟨Z1822,Z5528,Z1822,Z1822⟩,⟨(R u49 Z2528 49),(R Z7113 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3637,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z7519 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨Z2185,Z5756,Z2185,Z2185⟩,⟨Z2841,(R Z7694 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z929,Z4336,Z929,Z929⟩,⟨(R u93 Z1591 93),Z5413,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),Z6683,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,Z4556,Z1113,Z1113⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨Z2575,(R Z7203 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z343,Z3683,Z343,Z343⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨Z2067,(R Z5672 u103 103),Z2067,Z2067⟩,⟨Z2751,(R (R Z7570 u24 24) u40 40),Z2751,Z2751⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3874,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨Z2220,(R Z5792 u103 103),Z2220,Z2220⟩,⟨Z2879,(R Z7721 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z968,Z4380,Z968,Z968⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5439,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2395 45),(R Z6827 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3534,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1140,(R Z4630 u103 103),Z1140,Z1140⟩,⟨Z1870,Z5582,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z7312 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1326,Z5240,Z1326,Z1326⟩,⟨(R u109 Z2116 109),Z5698,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2776,Z7625,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z756 80),Z4207,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1469 29),Z5341,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R Z5823 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2939 113),(R (R Z7799 u40 40) u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z993,Z4427,Z993,Z993⟩,⟨Z1737,Z5462,Z1737,Z1737⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6876,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u127 Z3299 127) 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4449,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1753,Z5475,Z1753,Z1753⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6963 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z183,Z3543,Z183,Z183⟩,⟨(R Z1147 u94 94),(R Z4644 u103 103),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1885 45),Z5593,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2628,(R (R Z7336 u24 24) u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1331 u28 28),Z5247,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z2781,(R (R Z7637 u24 24) u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4218,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1474 29),Z5350,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u76 76),(R Z5833 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z2950 60),(R Z7818 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z4505,Z1031,Z1031⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R Z7060 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨Z1181,Z4702,Z1181,Z1181⟩,⟨Z1954,Z5619,Z1954,Z1954⟩,⟨(R Z2676 u124 124),(R Z7502 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3817,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1359 u94 94),Z5266,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2173,Z5732,Z2173,Z2173⟩,⟨Z2810,(R (R Z7667 u24 24) u44 44),Z2810,Z2810⟩⟩,⟨⟨Z906,Z4247,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5385,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),(R Z6201 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4531,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5535,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2549 113),(R Z7125 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3647,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1231,Z5208,Z1231,Z1231⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨Z2737,(R Z7541 u40 40),Z2737,Z2737⟩⟩,⟨⟨Z556,Z3856,Z556,Z556⟩,⟨Z1393,(R Z5287 u103 103),Z1393,Z1393⟩,⟨Z2203,(R Z5766 u103 103),Z2203,Z2203⟩,⟨Z2867,(R (R Z7706 u28 28) u40 40),Z2867,Z2867⟩⟩,⟨⟨Z934,Z4350,Z934,Z934⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u109 Z2360 109),(R Z6795 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),Z4595,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,(R Z5561 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R (R Z7231 u24 24) u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3708,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),Z5226,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5680 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2757,(R Z7582 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3879,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1412,Z5316,Z1412,Z1412⟩,⟨Z2225,Z5800,Z2225,Z2225⟩,⟨(R u128 Z2884 128),(R Z7742 u40 40),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z979,Z4394,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5448,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6833 u28 28),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R Z3316 u124 124) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z4454,Z1019,Z1019⟩,⟨Z1757,(R Z5481 u103 103),Z1757,Z1757⟩,⟨(R u49 Z2493 49),(R Z6977 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3568,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1166,Z4660,Z1166,Z1166⟩,⟨(R u109 Z1917 109),Z5599,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2645 60),(R (R Z7346 u28 28) u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z463 12),Z3765,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1337,Z5251,Z1337,Z1337⟩,⟨Z2156,Z5715,Z2156,Z2156⟩,⟨Z2785,(R (R Z7641 u24 24) u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4226,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1483 29),Z5358,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z5845,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z2960 60),Z7835,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z4516,Z1035,Z1035⟩,⟨(R Z1812 u103 103),Z5515,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R Z7095 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3617,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1187,Z4716,Z1187,Z1187⟩,⟨Z1961,(R Z5625 u103 103),Z1961,Z1961⟩,⟨(R Z2680 u124 124),(R Z7506 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),Z3823,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨Z2177,Z5738,Z2177,Z2177⟩,⟨(R u127 Z2818 127),(R (R Z7671 u24 24) u44 44),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z921,Z4272,Z921,Z921⟩,⟨(R u29 Z1565 29),Z5398,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),(R (R Z6465 u24 24) u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5540,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7146 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3656,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1238,Z5212,Z1238,Z1238⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨Z2744,(R Z7546 u44 44),Z2744,Z2744⟩⟩,⟨⟨(R Z560 u76 76),Z3861,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨(R Z2211 u44 44),Z5775,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 Z2871 128),(R (R Z7710 u28 28) u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z954,Z4362,Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5429,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6810 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,Z4604,Z1125,Z1125⟩,⟨Z1863,Z5568,Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z7245 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3716,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),Z5231,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u72 72),(R Z5685 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2768,(R Z7598 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z724,Z4195,Z724,Z724⟩,⟨Z1450,Z5325,Z1450,Z1450⟩,⟨Z2232,Z5807,Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z7761,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z983,Z4403,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6848 u40 40),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,(R (R Z3209 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z4482 u103 103),Z1023,Z1023⟩,⟨Z1762,(R Z5486 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2507 113),(R Z6990 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3574,Z218,Z218⟩,⟨(R Z1171 u24 24),Z4686,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨Z2660,(R Z7355 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R Z484 u14 14),Z3774,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1347,Z5256,Z1347,Z1347⟩,⟨(R Z2160 u44 44),Z5720,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2791,(R (R Z7652 u24 24) u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4234,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5365 u103 103),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u45 Z2302 45),Z5858,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,(R Z4521 u103 103),Z1039,Z1039⟩,⟨(R Z1817 u103 103),Z5521,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3632,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1195,Z5197,Z1195,Z1195⟩,⟨Z1966,(R Z5630 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R Z7514 u28 28) u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3827,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1383 u28 28),(R Z5277 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2182,Z5745,Z2182,Z2182⟩,⟨(R u127 Z2831 127),(R (R Z7689 u28 28) u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z925,Z4322,Z925,Z925⟩,⟨(R u93 Z1582 93),Z5406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),(R Z6541 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z4546,Z1101,Z1101⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z7150 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3679,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1251 u72 72),Z5216,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2001 u40 40),Z5665,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2748,Z7559,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z567 12),Z3866,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨Z2217,(R Z5789 u103 103),Z2217,Z2217⟩,⟨Z2876,(R (R Z7715 u28 28) u44 44),Z2876,Z2876⟩⟩,⟨⟨Z960,Z4377,Z960,Z960⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5435 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2384 45),(R (R Z6822 u24 24) u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨Z141,Z3528,Z141,Z141⟩,⟨Z1133,(R Z4623 u103 103),Z1133,Z1133⟩,⟨Z1867,Z5575,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7275 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z2107,Z5693,Z2107,Z2107⟩,⟨Z2773,(R Z7612 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R Z747 u16 16),Z4202,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5333,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2238,(R Z5818 u103 103),Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z7789,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z988,Z4416,Z988,Z988⟩,⟨Z1734,Z5458,Z1734,Z1734⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6863 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,(R u128 (R u127 Z3245 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z4494,Z1027,Z1027⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,Z4694,Z1177,Z1177⟩,⟨(R Z1948 u40 40),Z5610,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2667,(R Z7489 u24 24),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z502 78),Z3799,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1354 u94 94),Z5261,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2166,(R Z5726 u103 103),Z2166,Z2166⟩,⟨Z2803,(R (R Z7662 u24 24) u40 40),Z2803,Z2803⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4239,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5371,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),(R Z6057 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4525,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨(R u49 Z2529 49),(R Z7114 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3639,Z292,Z292⟩,⟨Z1199,Z5202,Z1199,Z1199⟩,⟨Z1970,Z5643,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z7523 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z550,Z3831,Z550,Z550⟩,⟨Z1389,Z5281,Z1389,Z1389⟩,⟨Z2186,(R Z5761 u103 103),Z2186,Z2186⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7697 u28 28) u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z930,(R Z4340 u103 103),Z930,Z930⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5418,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2337 45),(R Z6736 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R Z4559 u103 103),Z1114,Z1114⟩,⟨Z1855,Z5555,Z1855,Z1855⟩,⟨(R u49 Z2576 49),(R Z7207 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3684,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),Z5222,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z5674,Z2068,Z2068⟩,⟨Z2752,(R (R Z7571 u24 24) u44 44),Z2752,Z2752⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3875,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨Z2221,(R Z5794 u103 103),Z2221,Z2221⟩,⟨(R u128 Z2880 128),(R Z7725 u28 28),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z969,Z4386,Z969,Z969⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5441,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2397 45),(R Z6829 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3536,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1142 u94 94),(R Z4631 u103 103),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z7313 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,(R (R Z7633 u24 24) u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z757 80),Z4210,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1470 29),Z5345,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,(R Z5824 u103 103),Z2269,Z2269⟩,⟨(R Z2942 u125 125),(R (R Z7800 u40 40) u44 44),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z999,Z4428,Z999,Z999⟩,⟨Z1749,(R Z5465 u103 103),Z1749,Z1749⟩,⟨(R u80 Z2474 80),(R Z6893 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u127 Z3300 127) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,Z4450,Z1016,Z1016⟩,⟨Z1754,Z5476,Z1754,Z1754⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6971 u24 24) u28 28),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3563,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1148,Z4651,Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5594,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 Z2633 60),(R Z7338 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z455 u77 77),Z3762,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1333 u28 28),Z5248,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2144,Z5711,Z2144,Z2144⟩,⟨Z2782,(R (R Z7638 u24 24) u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4219,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1475 29),Z5352,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5838,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z2957 60),(R Z7819 u44 44),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z4506,Z1032,Z1032⟩,⟨Z1800,Z5510,Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z7065,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3614,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1183,Z4703,Z1183,Z1183⟩,⟨Z1956,Z5620,Z1956,Z1956⟩,⟨Z2677,(R Z7503 u24 24),Z2677,Z2677⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1360,Z5268,Z1360,Z1360⟩,⟨Z2174,Z5733,Z2174,Z2174⟩,⟨(R Z2813 u63 63),(R (R Z7668 u24 24) u44 44),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z907,Z4248,Z907,Z907⟩,⟨(R u29 Z1555 29),Z5388,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R Z6203 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4533,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5536,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2550 113),(R Z7129 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3649,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1232,Z5209,Z1232,Z1232⟩,⟨Z1975,(R Z5655 u103 103),Z1975,Z1975⟩,⟨Z2738,(R Z7542 u40 40),Z2738,Z2738⟩⟩,⟨⟨Z557,Z3858,Z557,Z557⟩,⟨Z1394,(R Z5288 u103 103),Z1394,Z1394⟩,⟨Z2204,Z5769,Z2204,Z2204⟩,⟨(R u128 Z2868 128),(R (R Z7707 u28 28) u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z936,Z4351,Z936,Z936⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5425,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2361 109),(R Z6798 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),Z4599,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R Z5562 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z7235 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3710,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1281 93),Z5228,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2759,(R Z7585 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3881,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1440,Z5318,Z1440,Z1440⟩,⟨Z2229,Z5802,Z2229,Z2229⟩,⟨(R u128 Z2886 128),(R Z7748 u44 44),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z980,Z4400,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5449,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R Z6836 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1020,Z4463,Z1020,Z1020⟩,⟨Z1759,(R Z5482 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2494 49),(R (R Z6984 u28 28) u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3569,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1167,Z4667,Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5600 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2646 60),(R Z7348 u28 28),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z473 12),Z3767,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1341,Z5252,Z1341,Z1341⟩,⟨(R Z2157 u44 44),(R Z5717 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2786,(R Z7643 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5361,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5848,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z2961 60),Z7844,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z4517,Z1036,Z1036⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7096 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3618,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1190,Z5193,Z1190,Z1190⟩,⟨Z1962,(R Z5626 u103 103),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7507 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3824,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨Z2820,(R Z7679 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z922,(R Z4282 u103 103),Z922,Z922⟩,⟨(R u29 Z1567 29),Z5401,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6467 u24 24) u44 44),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z4537,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R Z5543 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z7147 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3672,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1240,Z5213,Z1240,Z1240⟩,⟨(R Z1998 u40 40),Z5659,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2745,(R Z7547 u44 44),Z2745,Z2745⟩⟩,⟨⟨(R Z561 u76 76),Z3862,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1401,Z5294,Z1401,Z1401⟩,⟨(R Z2212 u44 44),Z5779,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2873,(R (R Z7712 u28 28) u44 44),Z2873,Z2873⟩⟩,⟨⟨Z957,Z4363,Z957,Z957⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5431,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6818 u24 24) u28 28),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z4608,Z1127,Z1127⟩,⟨Z1864,Z5570,Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z7249 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3718,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1293 93),Z5233,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨Z2769,Z7601,Z2769,Z2769⟩⟩,⟨⟨Z741,Z4196,Z741,Z741⟩,⟨(R Z1460 u76 76),Z5327,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨(R u49 Z2902 49),(R (R Z7769 u40 40) u44 44),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z984,Z4404,Z984,Z984⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6849 u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z4483 u103 103),Z1024,Z1024⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R (R Z7009 u40 40) u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4687,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1945 u40 40),Z5604,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2661,(R (R Z7370 u40 40) u44 44),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z491 78),Z3793,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1348,Z5258,Z1348,Z1348⟩,⟨(R Z2162 u44 44),Z5721,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2793,(R (R Z7653 u24 24) u44 44),Z2793,Z2793⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4235,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5864,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,(R Z4522 u103 103),Z1040,Z1040⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z7111 u24 24) u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3633,Z283,Z283⟩,⟨Z1196,Z5199,Z1196,Z1196⟩,⟨Z1967,Z5633,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z7515 u28 28) u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,⟨(R Z1384 u28 28),Z5278,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2183,Z5748,Z2183,Z2183⟩,⟨(R Z2836 u103 103),(R (R Z7690 u28 28) u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z926,Z4327,Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5408,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2332 45),(R Z6543 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,Z4547,Z1102,Z1102⟩,⟨Z1852,(R Z5551 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z7155 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3680,Z320,Z320⟩,⟨(R Z1252 u72 72),Z5217,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2002 u40 40),Z5667,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2749,(R (R Z7567 u24 24) u28 28),Z2749,Z2749⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3868,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1405,Z5301,Z1405,Z1405⟩,⟨Z2218,(R Z5790 u103 103),Z2218,Z2218⟩,⟨(R u128 Z2877 128),(R (R Z7716 u28 28) u44 44),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z962,Z4378,Z962,Z962⟩,⟨(R u80 Z1649 80),Z5437,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2386 45),(R Z6823 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3531,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1134,(R Z4624 u103 103),Z1134,Z1134⟩,⟨Z1868,Z5577,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z7285,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3735,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1315,Z5238,Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z5694,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2774,(R Z7613 u44 44),Z2774,Z2774⟩⟩,⟨⟨(R Z748 u16 16),Z4203,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5335,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2239,(R Z5819 u103 103),Z2239,Z2239⟩,⟨(R u113 Z2933 113),(R (R Z7797 u40 40) u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z989,Z4422,Z989,Z989⟩,⟨Z1735,Z5459,Z1735,Z1735⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6864 u44 44),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z4495,Z1028,Z1028⟩,⟨Z1783,Z5495,Z1783,Z1783⟩,⟨(R u113 Z2512 113),(R Z7056 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,Z4695,Z1178,Z1178⟩,⟨(R Z1950 u40 40),Z5612,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2670,(R Z7490 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z503 78),Z3801,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1355 u94 94),Z5262,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2170,(R Z5727 u103 103),Z2170,Z2170⟩,⟨Z2806,(R (R Z7663 u24 24) u40 40),Z2806,Z2806⟩⟩,⟨⟨Z883,Z4240,Z883,Z883⟩,⟨(R u29 Z1507 29),Z5375,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2308 45),(R Z6059 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z4527,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z7115 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3641,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1200,Z5203,Z1200,Z1200⟩,⟨Z1971,Z5645,Z1971,Z1971⟩,⟨(R Z2731 u125 125),(R Z7531 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z551,Z3832,Z551,Z551⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2187,(R Z5762 u103 103),Z2187,Z2187⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7698 u28 28) u44 44),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z931,Z4342,Z931,Z931⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),(R Z6740 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R Z4560 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z5557,Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R Z7215 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3688,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),Z5223,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2070,Z5675,Z2070,Z2070⟩,⟨Z2753,(R Z7572 u24 24),Z2753,Z2753⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3876,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,Z5313,Z1409,Z1409⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨(R u128 Z2881 128),(R Z7733 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z970,(R Z4390 u103 103),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6830 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3538,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1143 u94 94),(R Z4632 u103 103),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1873 45),Z5589,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R Z7320 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1328 u28 28),Z5242,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),Z5703,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,(R (R Z7634 u24 24) u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z758 80),Z4211,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1471 29),Z5346,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,(R Z5826 u103 103),Z2270,Z2270⟩,⟨Z2946,(R (R Z7801 u40 40) u44 44),Z2946,Z2946⟩⟩,⟨⟨Z1005,Z4434,Z1005,Z1005⟩,⟨Z1750,Z5468,Z1750,Z1750⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6947 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3304 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z4451,Z1017,Z1017⟩,⟨Z1755,Z5477,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R (R Z6974 u24 24) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3564,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1160,Z4655,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2636 60),(R Z7339 u24 24),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨Z1335,Z5249,Z1335,Z1335⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨Z2783,(R (R Z7639 u24 24) u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z813 80),(R Z4222 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1476 29),(R Z5355 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5839,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z2958 60),(R Z7824 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,Z4507,Z1033,Z1033⟩,⟨Z1801,Z5512,Z1801,Z1801⟩,⟨(R u113 Z2517 113),(R Z7083 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3615,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1184,Z4704,Z1184,Z1184⟩,⟨Z1957,Z5621,Z1957,Z1957⟩,⟨(R Z2678 u124 124),(R (R Z7504 u24 24) u40 40),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z3820,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1374,(R Z5269 u103 103),Z1374,Z1374⟩,⟨Z2175,Z5734,Z2175,Z2175⟩,⟨(R u127 Z2815 127),(R (R Z7669 u24 24) u44 44),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z908,Z4270,Z908,Z908⟩,⟨(R u29 Z1556 29),(R Z5392 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),(R (R Z6449 u24 24) u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z88,Z3434,Z88,Z88⟩,⟨(R u93 Z1077 93),Z4534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z7137 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3651,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1234,Z5210,Z1234,Z1234⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨Z2742,(R Z7543 u40 40),Z2742,Z2742⟩⟩,⟨⟨Z558,Z3859,Z558,Z558⟩,⟨Z1395,(R Z5290 u103 103),Z1395,Z1395⟩,⟨Z2209,Z5772,Z2209,Z2209⟩,⟨Z2869,(R (R Z7708 u28 28) u40 40),Z2869,Z2869⟩⟩,⟨⟨Z941,Z4352,Z941,Z941⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5426,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6806 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,Z4601,Z1122,Z1122⟩,⟨Z1861,(R Z5564 u103 103),Z1861,Z1861⟩,⟨(R u49 Z2589 49),(R (R Z7240 u28 28) u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3713,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5682 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2763,(R Z7590 u44 44),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4190,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1441,(R Z5319 u103 103),Z1441,Z1441⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨Z2889,(R Z7751 u44 44),Z2889,Z2889⟩⟩,⟨⟨Z981,Z4401,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5450,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6840 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,Z4470,Z1021,Z1021⟩,⟨Z1760,(R Z5483 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2505 49),(R (R Z6985 u28 28) u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3570,Z194,Z194⟩,⟨(R Z1169 u24 24),Z4675,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R u60 Z2648 60),(R Z7349 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z474 12),Z3769,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1342,Z5253,Z1342,Z1342⟩,⟨(R Z2158 u44 44),Z5718,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2787,(R (R Z7644 u24 24) u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4230,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5363,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z4519,Z1037,Z1037⟩,⟨(R Z1814 u103 103),Z5517,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,(R Z7099 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),Z3619,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1193,Z5194,Z1193,Z1193⟩,⟨Z1963,(R Z5627 u103 103),Z1963,Z1963⟩,⟨Z2705,(R Z7509 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z519 12),Z3825,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1381 u28 28),Z5273,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2179,Z5741,Z2179,Z2179⟩,⟨(R u127 Z2822 127),(R Z7680 u24 24),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z923,Z4294,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5403,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,(R (R Z6501 u28 28) u40 40),Z2329,Z2329⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,Z4538,Z1091,Z1091⟩,⟨Z1849,Z5546,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z7148 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1242,(R Z5214 u103 103),Z1242,Z1242⟩,⟨(R Z1999 u40 40),Z5661,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2746,(R Z7548 u44 44),Z2746,Z2746⟩⟩,⟨⟨(R Z562 u76 76),Z3863,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1402,Z5296,Z1402,Z1402⟩,⟨(R Z2213 u44 44),Z5781,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z2874 128),(R (R Z7713 u28 28) u44 44),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z958,Z4364,Z958,Z958⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5432,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2382,(R Z6820 u24 24),Z2382,Z2382⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z4615,Z1128,Z1128⟩,⟨Z1865,Z5572,Z1865,Z1865⟩,⟨(R u113 Z2603 113),(R (R Z7265 u40 40) u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3719,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1299 93),Z5235,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5688,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2770,(R (R Z7605 u40 40) u44 44),Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),Z4198,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5329,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z5812,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z7770 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z985,Z4414,Z985,Z985⟩,⟨Z1723,(R Z5456 u103 103),Z1723,Z1723⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6856 u40 40) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u128 (R u127 Z3243 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4491,Z1025,Z1025⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨(R u113 Z2509 113),(R Z7011 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4688,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1946 u40 40),Z5606,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2664,(R Z7374 u40 40),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3794,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1349,Z5259,Z1349,Z1349⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨Z2794,(R (R (R Z7660 u24 24) u40 40) u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4236,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5367,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),(R Z5981 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z4523 u103 103),Z1041,Z1041⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z7112 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3635,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1197,(R Z5200 u103 103),Z1197,Z1197⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R Z7516 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3829,Z531,Z531⟩,⟨(R Z1385 u28 28),Z5279,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2184,(R Z5753 u103 103),Z2184,Z2184⟩,⟨Z2840,(R Z7691 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z927,Z4328,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6681,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3015⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1112,Z4548,Z1112,Z1112⟩,⟨Z1853,Z5553,Z1853,Z1853⟩,⟨Z2574,Z7165,Z2574,Z2574⟩⟩,⟨⟨Z340,Z3682,Z340,Z340⟩,⟨(R Z1253 u72 72),Z5218,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2003,Z5670,Z2003,Z2003⟩,⟨Z2750,(R Z7568 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3873,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2219,(R Z5791 u103 103),Z2219,Z2219⟩,⟨Z2878,(R Z7720 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z967,Z4379,Z967,Z967⟩,⟨(R u128 Z1650 128),Z5438,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2393 45),(R Z6825 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3533,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1137,(R Z4627 u103 103),Z1137,Z1137⟩,⟨Z1869,Z5579,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7308 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,Z3737,Z429,Z429⟩,⟨Z1316,(R Z5239 u103 103),Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z5696,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2775,(R Z7614 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z755 80),Z4206,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1468 29),Z5338,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R Z5821 u103 103),Z2240,Z2240⟩,⟨(R u113 Z2934 113),(R (R Z7798 u40 40) u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z992,Z4425,Z992,Z992⟩,⟨Z1736,Z5460,Z1736,Z1736⟩,⟨(R u80 Z2470 80),(R Z6865 u44 44),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3333,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,Z4496,Z1029,Z1029⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨(R u113 Z2513 113),(R Z7057 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3594,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1179,Z4696,Z1179,Z1179⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨Z2673,(R Z7493 u40 40),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z504 78),Z3811,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1356 u94 94),Z5263,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2171,(R Z5728 u103 103),Z2171,Z2171⟩,⟨(R Z2808 u63 63),(R (R Z7664 u24 24) u40 40),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z894,Z4245,Z894,Z894⟩,⟨(R u29 Z1509 29),Z5377,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),(R Z6137 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1056 29),Z4528,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5533,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2531 49),(R (R Z7120 u28 28) u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3642,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1228,Z5204,Z1228,Z1228⟩,⟨Z1972,Z5648,Z1972,Z1972⟩,⟨Z2734,(R (R Z7539 u40 40) u44 44),Z2734,Z2734⟩⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,⟨Z1391,(R Z5285 u103 103),Z1391,Z1391⟩,⟨Z2188,(R Z5763 u103 103),Z2188,Z2188⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7699 u28 28),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z932,Z4344,Z932,Z932⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5420,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2357 109),(R Z6767 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4569,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,(R Z5559 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R (R Z7227 u24 24) u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3699,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),Z5224,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨Z2754,(R (R Z7580 u28 28) u40 40),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3877,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1410,Z5314,Z1410,Z1410⟩,⟨Z2223,Z5797,Z2223,Z2223⟩,⟨Z2882,(R Z7734 u44 44),Z2882,Z2882⟩⟩,⟨⟨Z971,(R Z4391 u103 103),Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6831 u28 28) u40 40),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3540,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1145 u94 94),(R Z4635 u103 103),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1879 45),(R Z5590 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),(R (R Z7332 u24 24) u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1329 u28 28),Z5243,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2128 109),Z5708,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,(R (R (R Z7635 u24 24) u28 28) u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z759 80),Z4215,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1472 29),Z5347,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,(R Z5828 u103 103),Z2273,Z2273⟩,⟨(R u60 Z2947 60),(R Z7809 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4435,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1751,Z5471,Z1751,Z1751⟩,⟨(R u128 Z2478 128),(R Z6951 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44655 ok44655)
