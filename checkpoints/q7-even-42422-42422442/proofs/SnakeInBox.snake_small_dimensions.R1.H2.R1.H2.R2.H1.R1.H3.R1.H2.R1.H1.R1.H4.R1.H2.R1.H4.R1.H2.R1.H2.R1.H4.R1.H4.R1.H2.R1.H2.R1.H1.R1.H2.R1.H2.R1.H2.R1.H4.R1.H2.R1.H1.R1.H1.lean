import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s26498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 864791188845625398) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 108863999754296) (lf 59928551661581) (lf 59928551661581)) (lf 202317522370664)) (node (node (lf 10268778631) (lf 100065759117336) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664260750) (lf 140750776918086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 9002947964452679057476) (lf 14295916691) (lf 14295916691)) (lf 1139544861982818492)) (node (node (lf 79724123619464) (lf 95669054717996) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542169) (lf 9076842994153359736840) (lf 35737953542169) (lf 35737953542169)) (lf 6510321749) (lf 3359035)) (node (node (lf 1677893641) (lf 138552827412566) (lf 1677893641) (lf 1677893641)) (node (lf 12819226783) (lf 8560226080294565445652) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 3506545))) (node (node (node (lf 1089541) (lf 112163272900684) (lf 1089541) (lf 1089541)) (node (lf 101166211170440) (lf 9298167931624653324364) (lf 101166211170440) (lf 101166211170440)) (node (lf 8117504253868195217548) (lf 129755660517446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461)) (node (node (lf 9887797105876965343236) (lf 7527046284777389129752) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 7674512142180183867400) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 1153049061244076102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 46732801155093) (lf 11677581358) (lf 46732801155093) (lf 46732801155093)) (node (lf 499763) (lf 1153030365653811212) (lf 499763) (lf 499763)) (lf 6376054815) (lf 3375433)) (node (node (lf 1269899) (lf 1134993975838097438) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 130851950936086) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 3506557))) (node (node (node (lf 11074117765) (lf 9664315408) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 10403086356) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 135255768875116) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 43432789811215) (lf 7822230218754297856024) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 101164197019656) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1153051262549065832) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 30238650343447) (lf 112162400469046) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 8560226076996030562318) (lf 1564827) (lf 1564827)) (lf 1153045214564942032) (lf 3359063)) (node (node (lf 6509764625) (lf 7527136368864564609070) (lf 6509764625) (lf 6509764625)) (node (lf 1026937276495052932) (lf 9076734915458884042774) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315742765) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 7084369458605781860368) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 13154607172) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 8781587028970692018232) (lf 5436448785) (lf 5436448785)) (lf 1024123)) (node (node (lf 783713206178758790) (lf 1008889885857792024) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 8707745983091911983112) (lf 135801968418967) (lf 135801968418967)) (lf 778315) (lf 3309863)) (node (node (lf 100615985488007) (lf 14362001480) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 108861583835156) (lf 16980091061) (lf 16980091061)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 15369347237) (lf 9298113871936450363438) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 17181212708) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930401964) (lf 1597512)))) (node (node (node (node (lf 1204357) (lf 1134993975838007326) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 1135007169977581622) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912724082829) (lf 130854232637496) (lf 114912724082829) (lf 114912724082829)) (lf 7986913395)) (node (node (lf 10268844169) (lf 10201186328) (lf 10268844169) (lf 10268844169)) (node (lf 7717969971) (lf 1099008059705819244) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 9076843027138708570180) (lf 1744981) (lf 1744981)) (lf 17248936127)) (node (node (lf 1204243) (lf 11543314476) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 1153052355618258952) (lf 106115288719541) (lf 106115288719541)) (lf 8389369941) (lf 3350935)) (node (node (lf 10268893333) (lf 9297942726354516951070) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047702584) (lf 8707908119275567382548) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231) (lf 3424633))) (node (node (node (lf 4630585349) (lf 7084234350616960499728) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213000) (lf 698139315229851656) (lf 127555698213000) (lf 127555698213000)) (node (lf 8707854109071898083468) (lf 129756331606096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461525)) (node (node (lf 112711552835723) (lf 7084333434206809341976) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 82472499068936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 1153055658313941062) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3449251)) (node (node (lf 117108257235091) (lf 138550143057966) (lf 117108257235091) (lf 117108257235091)) (node (lf 516139) (lf 1153051256375050252) (lf 516139) (lf 516139)) (lf 15101321375) (lf 3391821)) (node (node (lf 855771350710796430) (lf 9297969755648862617644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 8560117995003019984918) (lf 1613893) (lf 1613893)) (lf 860263) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 10403102742) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 7305793459875714990136) (lf 44535523155985) (lf 44535523155985)) (lf 16577880247)) (node (node (lf 87420906365067) (lf 819738700300075032) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 127552476479496) (lf 65424767508503) (lf 65424767508503)) (lf 15101255833) (lf 3490079)) (node (node (lf 84023517546404981246148614) (lf 123157516910646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855787295240175770) (lf 8707908115977032499214) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990885) (lf 3490135)) (node (node (lf 303139) (lf 95662746697774) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 8781713111068560949270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315497005) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 8265006115321614434320) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 15838961772) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223377) (lf 1153051259327840312) (lf 6510223377) (lf 6510223377)) (lf 14020088513050675347516)) (node (node (lf 44531361898509) (lf 94568603549726) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 7674737322161552801800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 116561923440716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 17181081620) (lf 4362592303) (lf 4362592303)) (lf 7315693637) (lf 3162467)) (node (node (lf 99517413499013) (lf 819754093060210740) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077023300) (lf 101166210285606) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7449960495) (lf 639043)))) (node (node (node (node (lf 1204359) (lf 94568939372588) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 8265096213702441074752) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301381) (lf 108864805060676) (lf 121510062301381) (lf 121510062301381)) (lf 16577880275)) (node (node (lf 9597722763) (lf 138548666662936) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 6789032397843495747592) (lf 12282388627) (lf 12282388627)) (node (lf 16443416787) (lf 1153055658179723332) (lf 16443416787) (lf 16443416787)) (lf 140753462083774)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719513) (lf 101164465455116) (lf 106115288719513) (lf 106115288719513)) (lf 16980386013) (lf 3473729)) (node (node (lf 12416393365) (lf 7896017198347805163550) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231151800) (lf 1153055654958497812) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6912794663) (lf 3539321))) (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (node (lf 3154468875) (lf 891797947497889800) (lf 3154468875) (lf 3154468875)) (node (lf 43435743043599) (lf 17181573200) (lf 43435743043599) (lf 43435743043599)) (lf 1135041812513980628)) (node (node (lf 112711552835717) (lf 7822203197156533583896) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 7674521149379438624776) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 9076843033735778336848) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 117110136316053) (lf 112162266251316) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007659) (lf 90169483231246) (lf 1007659) (lf 1007659)) (lf 1843297) (lf 3359055)) (node (node (lf 8191210140077751713934) (lf 9298167914032467279916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 9002893895968383074326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449976939) (lf 1135014318145765392))) (node (node (node (lf 1543577607) (lf 9297870661063897497616) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 11007123492) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 1153029269094957112) (lf 6510223439) (lf 6510223439)) (lf 1112522164304265398)) (node (node (lf 96217938927759) (lf 864774696573861912) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104703966975552176150) (lf 7231952413996934955016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14363033752) (lf 3227941)) (node (node (lf 87421443301511) (lf 12885540928) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389140541) (lf 7305586274501646270484) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3440987)) (node (node (lf 1400995) (lf 1135002771931070510) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 101166076067876) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307900154029) (lf 12215148598))) (node (node (node (lf 1122313) (lf 9298077826646756917264) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 2097307) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027423888) (lf 8560181070686570725444) (lf 14027423888) (lf 14027423888)) (lf 141304224719085)) (node (node (lf 1140957193) (lf 105563719991326) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9076689871766028861448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 3506479)) (node (node (lf 7896026205551489900678) (lf 14227767374) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 8560172037099036901396) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 3391851)) (node (node (lf 8412526040113556504708) (lf 7822284277342989189172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 7674674288259443916838) (lf 5302231115) (lf 5302231115)) (lf 16040943791) (lf 14228676692)))) (node (node (node (node (lf 1335435) (lf 112163272884296) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 116553870327880) (lf 12416491657) (lf 12416491657)) (node (lf 121509793800333) (lf 130855037943876) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 13624500363) (lf 711652309242986520) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 5534689829625983565832) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 9002947965552190685254) (lf 14832803989) (lf 14832803989)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 127552744914956) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3178821)) (node (node (lf 221203) (lf 864777995108745246) (lf 221203) (lf 221203)) (node (lf 565315) (lf 8707610882799672016918) (lf 565315) (lf 565315)) (lf 15638257831) (lf 3391869))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 891797947766325260) (lf 15772000427) (lf 15772000427)) (node (lf 100949364581849158054887438) (lf 135255500439656) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1135041811574325428)) (node (node (lf 918828891447050372) (lf 6715425574329711493144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 90169080578056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 1153051260938453072) (lf 14967038103) (lf 14967038103)) (lf 3244301)) (node (node (lf 954862087250813074) (lf 123157382692916) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548459) (lf 17181032462) (lf 1548459) (lf 1548459)) (lf 17248821471) (lf 3539279)) (node (node (lf 4362330129) (lf 7896026214343152943150) (lf 4362330129) (lf 4362330129)) (node (lf 117111747289221) (lf 9076689879462610255894) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 13087473688))) (node (node (node (lf 2617434119) (lf 7527082309176361648144) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674252) (lf 1071947981182058534) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448841) (lf 9076689898154307928120) (lf 5436448841) (lf 5436448841)) (lf 206716105818216)) (node (node (lf 711647915559436422) (lf 918817892102406168) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091735) (lf 1153022668803866632) (lf 105015777091735) (lf 105015777091735)) (lf 761939) (lf 3162407)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 1153003977911222292) (lf 12953559221) (lf 12953559221)) (lf 1925315) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 954858784151945262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 127554355527716) (lf 40136939708425) (lf 40136939708425)) (lf 139104127393965) (lf 12885450816))) (node (node (node (lf 9740205143287027277830) (lf 86871619387416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 131403384938639) (lf 1044942876092203076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1153030369411907652) (lf 1728595) (lf 1728595)) (lf 1153060609204256988)) (node (node (lf 79724190736521) (lf 116558836432926) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 8781587002582412951560) (lf 3825655861) (lf 3825655861)) (lf 1728667) (lf 3359031)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 8560181044298291658772) (lf 1581247) (lf 1581247)) (lf 16443613413) (lf 3408241)) (node (node (lf 10847144907794593103878) (lf 1008905279020580916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053954476615417994) (lf 9076734924254977064998) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449976913) (lf 15033172003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16912449603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 8265006136212335362102) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 114361557975096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 202317522370640)) (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664227982) (lf 1044949473161969744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 9076734940747651481668) (lf 16309215443) (lf 16309215443)) (lf 17249001711)) (node (node (lf 114358941237388) (lf 98967589650476) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362543157) (lf 1153049057083326472) (lf 4362543157) (lf 4362543157)) (lf 6510321741) (lf 3391803)) (node (node (lf 3825410069) (lf 138553498501216) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 8707800032884510294036) (lf 1564847) (lf 1564847)) (lf 15369543845) (lf 3252619))) (node (node (node (lf 872488965) (lf 1135019269370642508) (lf 872488965) (lf 872488965)) (node (lf 127555698213028) (lf 1008923970718318670) (lf 127555698213028) (lf 127555698213028)) (node (lf 8707800064226900869260) (lf 130855172161606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213)) (node (node (lf 81000834017446539126980612) (lf 8264916047727113371672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 8559955857719852957704) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 8781713137456840015942) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 83418980840614172431630340) (lf 116559910174766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499755) (lf 8707800028486463782924) (lf 499755) (lf 499755)) (lf 6375989279) (lf 3408201)) (node (node (lf 1302559) (lf 9298113863140357341214) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 135249997512726) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3539325))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 936833944576983060) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 17181802604) (lf 44535523156041) (lf 44535523156041)) (lf 7986798647)) (node (node (lf 43433863553039) (lf 8264952076524132401176) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 107761266884616) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1153052362329145452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359007)) (node (node (lf 47830836387863) (lf 12214452278) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 8707800029585975410702) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 3408215)) (node (node (lf 6510092313) (lf 864786791201767470) (lf 6510092313) (lf 6510092313)) (node (lf 47834058006599) (lf 8707908120375079010326) (lf 47834058006599) (lf 47834058006599)) (lf 7315693613) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 864770298124697616) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 13288824902) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 9002947957855609290808) (lf 6510223433) (lf 6510223433)) (lf 1007723)) (node (node (lf 1187857) (lf 1134990677303214104) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 9002893888271801679880) (lf 105015642742935) (lf 105015642742935)) (lf 778267) (lf 3326247)) (node (node (lf 118208171532423) (lf 15033172040) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 114359142055956) (lf 16980091053) (lf 16980091053)) (lf 1876069) (lf 3490145)) (node (node (lf 12148056197) (lf 8265105211006091182126) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 9076689887159191650340) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413527748780) (lf 13690830915)))) (node (node (node (node (lf 1335429) (lf 107213927022636) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1008906378532208694) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 134152767569976) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691)) (node (node (lf 684626317392527492) (lf 116558433779736) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282405043) (lf 140753864188020) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879364) (lf 1153049061109858372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140753999085790)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 1153055654153191432) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 3375425)) (node (node (lf 10268893321) (lf 7084360459103108497438) (lf 10268893321) (lf 10268893321)) (node (lf 141300197744825) (lf 9003056024455457079316) (lf 141300197744825) (lf 141300197744825)) (lf 7449927751) (lf 3449251))) (node (node (node (lf 1409392645) (lf 7526956208386795044880) (lf 1409392645) (lf 1409392645)) (node (lf 127555698196616) (lf 698140414741495816) (lf 127555698196616) (lf 127555698196616)) (node (lf 61028331806791) (lf 130855843250256) (lf 61028331806791) (lf 61028331806791)) (lf 139104664461493)) (node (node (lf 95117487743109) (lf 783709902878392344) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 6789077433839769534472) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 1153056757825585222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3482023)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (node (lf 516123) (lf 82472901722126) (lf 516123) (lf 516123)) (lf 1827031) (lf 3440973)) (node (node (lf 999886538786652302) (lf 8265006130714777223212) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 7305793441184017317910) (lf 46734412161093) (lf 46734412161093)) (lf 860261) (lf 9664225296))) (node (node (node (lf 7231862348606289805445) (lf 6641539514444890226704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 10067337238) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 7674728341350577111096) (lf 53331750412361) (lf 53331750412361)) (lf 16577781975)) (node (node (lf 96216999387275) (lf 8264961083723387158552) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 129751499767816) (lf 65424633159703) (lf 65424633159703)) (lf 15101239449) (lf 3277089)) (node (node (lf 87421443301523) (lf 138550679928886) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 1153051256509267982) (lf 1548349) (lf 1548349)) (lf 1876163) (lf 3539287)) (node (node (lf 319523) (lf 954858784151896110) (lf 319523) (lf 319523)) (node (lf 126458200121538) (lf 1153051257046138902) (lf 126458200121538) (lf 126458200121538)) (lf 68726792233005) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 918813493921644560) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 15973179502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085556881) (lf 9076897063737167347768) (lf 123709085556881) (lf 123709085556881)) (lf 14020088513050675216444)) (node (node (lf 1140973577) (lf 95668115193886) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 8560181037701221892104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 3359023)) (node (node (lf 7895918115861830975622) (lf 117661435084876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 8560117993903508357140) (lf 4362592287) (lf 4362592287)) (lf 7315693605) (lf 3195235)) (node (node (lf 125906229502117) (lf 8264961099116549947444) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101424440460528091144) (lf 114360350015526) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 7449927759) (lf 1597518)))) (node (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 9298113881832055013440) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323589) (lf 114362363281476) (lf 130306155323589) (lf 130306155323589)) (lf 16577880243)) (node (node (lf 13624254603) (lf 6420178589958019465240) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 8707493781512778776584) (lf 16308953267) (lf 16308953267)) (node (lf 14295916693) (lf 1153056757691367492) (lf 14295916693) (lf 14295916693)) (lf 135255903944894)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 107761535320076) (lf 12416639129) (lf 12416639129)) (lf 14832804045) (lf 3506497)) (node (node (lf 12416393353) (lf 9297969747952281223198) (lf 12416393353) (lf 12416393353)) (node (lf 140750441922748) (lf 1153056754470141972) (lf 140750441922748) (lf 140750441922748)) (lf 16040927463) (lf 3187075))) (node (node (node (lf 4630683653) (lf 94567664025616) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 1044920334828765192) (lf 7181033515) (lf 7181033515)) (node (lf 61028197523471) (lf 129757942218856) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513980596)) (node (node (lf 774698310208405636) (lf 7895990173451506008088) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 8559964864919107715080) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650899) (lf 1153049061915164752) (lf 16577650899) (lf 16577650899)) (lf 3293449)) (node (node (lf 117110136283269) (lf 12080234548) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 1153012773601722382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510321745) (lf 3440975)) (node (node (lf 2080579601) (lf 8264952088618760306734) (lf 2080579601) (lf 2080579601)) (node (lf 97926681115941660810297348) (lf 7674737329858134196246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 109412288176133265261412394) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 7527046280379342618640) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 936838892849070116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412305) (lf 7674737348549831868472) (lf 53331750412305) (lf 53331750412305)) (lf 7986913385)) (node (node (lf 96217938911371) (lf 8265006119719660945432) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 7305739390291907379208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15034138776) (lf 3260709)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 7674521155976508391444) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3473755)) (node (node (lf 1466531) (lf 918829986730311726) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 107763145932836) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104127590605) (lf 12214362166))) (node (node (node (lf 40133852274697) (lf 954842291477528592) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971431) (lf 140749837393976) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734800) (lf 8707755023276515573828) (lf 123159329734800) (lf 123159329734800)) (lf 141304224719069)) (node (node (lf 44531361882121) (lf 10603790366) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1153030365385375752) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 3522863)) (node (node (lf 7896026205551422750854) (lf 14362001486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 8707745989688981749780) (lf 12953575607) (lf 12953575607)) (lf 16443580645) (lf 3457387)) (node (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 8560226090190170095654) (lf 15772262603) (lf 15772262603)) (lf 16040911023) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 5235081283) (lf 1597579) (lf 1597579)) (node (lf 15637880997) (lf 117653516173384) (lf 15637880997) (lf 15637880997)) (node (lf 130305886822541) (lf 17181474884) (lf 130305886822541) (lf 130305886822541)) (lf 8389566549)) (node (node (lf 7453250302387237781643) (lf 7895918115857467949080) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 6789068426640514777096) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416773) (lf 9076734941847163109446) (lf 16443416773) (lf 16443416773)) (lf 141304224555201)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 17181016076) (lf 12953526425) (lf 12953526425)) (lf 6510338127) (lf 3293509)) (node (node (lf 221195) (lf 86866653675550) (lf 221195) (lf 221195)) (node (lf 581699) (lf 101165136543766) (lf 581699) (lf 581699)) (lf 16577847527) (lf 3416479))) (node (node (node (lf 11074084997) (lf 105562780467216) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 1044920335097200652) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 17181769832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543)) (node (node (lf 918828891648401540) (lf 7084360455804573614104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 91268592222216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650887) (lf 9076870055333542608976) (lf 16577650887) (lf 16577650887)) (lf 3260685)) (node (node (lf 7822230218758660702340) (lf 138550545711156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 7674674275065304383502) (lf 1548443) (lf 1548443)) (lf 15101305041) (lf 3391829)) (node (node (lf 6509813777) (lf 8264961095818015064110) (lf 6509813777) (lf 6509813777)) (node (lf 1026937276964839618) (lf 8560226081394077073430) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040943787) (lf 1134990677303123992))) (node (node (node (lf 4765048839) (lf 810727102998806544) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 12348489755) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 1153030368606601272) (lf 44535388905489) (lf 44535388905489)) (lf 206716105818168)) (node (node (lf 783705509597364358) (lf 7822338305145354944536) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 7305793433487435923464) (lf 101717107859607) (lf 101717107859607)) (lf 761931) (lf 3211559)) (node (node (lf 100615985488019) (lf 13690830920) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 90169885884436) (lf 12953559213) (lf 12953559213)) (lf 1925283) (lf 3375457)) (node (node (lf 10773348927598900822020) (lf 963865983540903982) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 129753378816036) (lf 57729796874311) (lf 57729796874311)) (lf 1135037413930598604) (lf 13087801408))) (node (node (node (lf 9740205143287027277828) (lf 94568200896536) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 855780147877691534) (lf 140750642700356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 8560226106682844512324) (lf 5839167571) (lf 5839167571)) (lf 1153060609204256956)) (node (node (lf 114908697059469) (lf 117658348077086) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558553) (lf 9002947931467330224136) (lf 35737953558553) (lf 35737953558553)) (lf 1663131) (lf 3424567)) (node (node (lf 31337759301653) (lf 123159530176596) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 8707754996888236507156) (lf 12819292335) (lf 12819292335)) (lf 15906676933) (lf 3441009)) (node (node (lf 10847144912192639614982) (lf 8265096207105371308084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 8707908129171172032550) (lf 1679437) (lf 1679437)) (lf 7449944145) (lf 15033720928))))) (node (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 100060793208886) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947084) (lf 127555697705016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522337872)) (node (node (lf 9731907717) (lf 10201137176) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 140753058881640) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1153035866970128452) (lf 14430134419) (lf 14430134419)) (lf 17249001695)) (node (node (lf 114358941237384) (lf 100067101294636) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825639449) (lf 8781713103371979554824) (lf 3825639449) (lf 3825639449)) (lf 8389402717) (lf 3473723)) (node (node (lf 31337759285257) (lf 783713201815928862) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 9002947938064399990804) (lf 1564831) (lf 1564831)) (lf 1892455) (lf 3375481))) (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 1135030259721961550) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854109071898132620) (lf 17181491270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181)) (node (node (lf 95117487743115) (lf 9297933715856727310360) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 8707529810309797806088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 1153051260267364422) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 117659421818926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499739) (lf 1153035863212032012) (lf 499739) (lf 499739)) (lf 15101321431) (lf 3424585)) (node (node (lf 2080563215) (lf 9298122870339612098590) (lf 2080563215) (lf 2080563215)) (node (lf 1663171) (lf 17181098006) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3383707))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 1044920335634071572) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750412365) (lf 17181818990) (lf 53331750412365) (lf 53331750412365)) (lf 7986667575)) (node (node (lf 43433863667727) (lf 9297969744653746339864) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 108860778528776) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255893) (lf 1153055660864077932) (lf 15101255893) (lf 15101255893)) (lf 3408159)) (node (node (lf 47832447000599) (lf 116560447045686) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 8781587005880947834894) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3424599)) (node (node (lf 6510092305) (lf 7822284274044454305838) (lf 6510092305) (lf 6510092305)) (node (lf 56630687948871) (lf 9003056025554968707094) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 11544059948))) (node (node (node (lf 10134610055) (lf 864770298527350800) (lf 10134610055) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 13959913552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 9076734934150581715000) (lf 53331750363153) (lf 53331750363153)) (lf 2072701)) (node (node (lf 9346855575561) (lf 8265105198911463276568) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9076680864566774104072) (lf 135801968320663) (lf 135801968320663)) (lf 680011) (lf 3375405)) (node (node (lf 118209782210711) (lf 16912449608) (lf 118209782210711) (lf 118209782210711)) (node (lf 1135012671898681516) (lf 129752305074196) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7047258181) (lf 3514795)) (node (node (lf 15369412773) (lf 9298122879135705120814) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 8707908128071660404772) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 13691805772)))) (node (node (node (node (lf 1597573) (lf 918828892922937388) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 963875879145504832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 135252279214136) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547)) (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 140753998405750) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 8781713136357328388164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140753999085758)) (node (node (lf 10134659219) (lf 11543363628) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 1153056753664835592) (lf 101717107974297) (lf 101717107974297)) (lf 15101305045) (lf 3408193)) (node (node (lf 12416393367) (lf 810734799580200990) (lf 12416393367) (lf 12416393367)) (node (lf 141300197728441) (lf 1153049057888632852) (lf 141300197728441) (lf 141300197728441)) (lf 7449927719) (lf 3473785))) (node (node (node (lf 2483134469) (lf 684626313432203280) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 10402988040) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 134154378182736) (lf 44535523106831) (lf 44535523106831)) (lf 139104664330421)) (node (node (lf 112709673787525) (lf 7527055291976643887128) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 7231799291609604079624) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419007622332438) (lf 8707908152260916215888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3547567)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 7674521152677973508110) (lf 417835) (lf 417835)) (lf 14967038111) (lf 3457357)) (node (node (lf 999903581552459926) (lf 1135001672419442732) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734143692805) (lf 7674728322658879438870) (lf 46734143692805) (lf 46734143692805)) (lf 860233) (lf 13087408144))) (node (node (node (lf 1105927) (lf 7526983229984559317008) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1044920335768289302) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 8560172056890246201400) (lf 5436465225) (lf 5436465225)) (lf 16577781943)) (node (node (lf 87420906365063) (lf 864774696171208728) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 130851011411976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15034138836) (lf 3178789)) (node (node (lf 100615582834835) (lf 12885491776) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 6789077440436839301140) (lf 4362575925) (lf 4362575925)) (lf 1876131) (lf 3359067)) (node (node (lf 1351843) (lf 963865983540854830) (lf 1351843) (lf 1351843)) (node (lf 117661100425350) (lf 1153056754604359702) (lf 117661100425350) (lf 117661100425350)) (lf 139104127639757) (lf 12080144436))) (node (node (node (lf 13355901063) (lf 79170072281104) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 16510050422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097868) (lf 1153055657374416952) (lf 15034097868) (lf 15034097868)) (lf 14020088513050138345532)) (node (node (lf 44531361898505) (lf 98966650126366) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 8707754990291166740488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3408175)) (node (node (lf 7896026205551489900690) (lf 123158993305676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 7305793440084505690132) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 3309923)) (node (node (lf 125905692565637) (lf 9297978767246163886132) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077023240) (lf 135251071254566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 7449927727) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 107214061240366) (lf 1597575) (lf 1597575)) (node (lf 15637880999) (lf 8265105220901695832128) (lf 15637880999) (lf 15637880999)) (node (lf 114912724033677) (lf 127556503011396) (lf 114912724033677) (lf 114912724033677)) (lf 16309182643)) (node (node (lf 11476787339) (lf 6641539518842936737816) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 8559928836122088685576) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 8560226107782356140102) (lf 134704470319301) (lf 134704470319301)) (lf 17249050849)) (node (node (lf 14161207443) (lf 138550008840236) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 108861046964236) (lf 12953526453) (lf 12953526453)) (lf 16980353237) (lf 3522881)) (node (node (lf 828746454143238280) (lf 819741998834958366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 90170020102166) (lf 140750441922744) (lf 140750441922744)) (lf 16577798375) (lf 3219847))) (node (node (node (lf 4630814725) (lf 95667175669776) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465414) (lf 130857453863016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513849524)) (node (node (lf 918813498284261508) (lf 8264925054926368129048) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 8707538817509052563464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 8781713142954398154832) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 116560312827956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 108861181181966) (lf 1564861) (lf 1564861)) (lf 1585320401457348688) (lf 3457359)) (node (node (lf 4362330137) (lf 819750794525327406) (lf 4362330137) (lf 4362330137)) (node (lf 97926681115943859833552900) (lf 8560181045397803286550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040960235) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 9297933711458680799248) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674276) (lf 1044925283906158628) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465169) (lf 8560181064089500958776) (lf 5436465169) (lf 5436465169)) (lf 7986913337)) (node (node (lf 96217938911367) (lf 9298023787849274884120) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 7674674271766769500168) (lf 101717107957911) (lf 101717107957911)) (lf 15034122392) (lf 3309861)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 8559964871516177481748) (lf 8389107765) (lf 8389107765)) (lf 1892515) (lf 3490139)) (node (node (lf 1351717) (lf 7822338317239982850094) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 108862657576996) (lf 44535120453701) (lf 44535120453701)) (lf 139104127590573) (lf 13087719478))) (node (node (node (lf 9739988966106397196292) (lf 1134986279256702992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 891820488761327684) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034097808) (lf 9002902928456405270596) (lf 15034097808) (lf 15034097808)) (lf 141304224653533)) (node (node (lf 5435957261) (lf 112160789856286) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 8560226073697495678984) (lf 35737953558581) (lf 35737953558581)) (lf 1826971) (lf 3391797)) (node (node (lf 1253401) (lf 15033172046) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 9002893894868871446548) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 3285391)) (node (node (lf 30239724199943) (lf 9298023803242437673012) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980235) (lf 8707800042780114944038) (lf 13758980235) (lf 13758980235)) (lf 131407344877742) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 13086867528) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 138546787237960) (lf 15637717129) (lf 15637717129)) (node (lf 130306960629901) (lf 114362497499206) (lf 130306960629901) (lf 130306960629901)) (lf 8389566517)) (node (node (lf 1155085) (lf 9297870665461944008728) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7231790284410349322248) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295802005) (lf 1153035867104346182) (lf 14295802005) (lf 14295802005)) (lf 141304157438144)) (node (node (lf 29138736029715) (lf 11677532206) (lf 29138736029715) (lf 29138736029715)) (node (lf 864792845495992472) (lf 7674674273965792755724) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510338079) (lf 3342661)) (node (node (lf 1302683) (lf 918821190637289502) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 114359276273686) (lf 614467) (lf 614467)) (lf 16040911047) (lf 3441021))) (node (node (node (lf 13221568645) (lf 9664266256) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 10403037198) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929432590) (lf 130857722298476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986896983)) (node (node (lf 1171471) (lf 7527082313574408159256) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8707610875103090622472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 9076897076931306881104) (lf 14430036119) (lf 14430036119)) (lf 3244303)) (node (node (lf 954862087250813060) (lf 105565330604086) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564851) (lf 7674737325460087685134) (lf 1564851) (lf 1564851)) (lf 17248821469) (lf 3424597)) (node (node (lf 6510092319) (lf 9297978763947629002798) (lf 6510092319) (lf 6510092319)) (node (lf 954875284410613892) (lf 8707800033984021921814) (lf 954875284410613892) (lf 954875284410613892)) (lf 1071986469458493610) (lf 10603487262))) (node (node (node (lf 9597689991) (lf 7822230214356251344912) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 12349300792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223437) (lf 8560226100085774745656) (lf 6510223437) (lf 6510223437)) (lf 206716105719864)) (node (node (lf 783713206245908618) (lf 9298077831044803428376) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669463) (lf 7674728314962298044424) (lf 135802102669463) (lf 135802102669463)) (lf 761883) (lf 3227943)) (node (node (lf 118208171532435) (lf 639048) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 101165002326036) (lf 16980123837) (lf 16980123837)) (lf 1990851) (lf 3408225)) (node (node (lf 12148121765) (lf 1135002771931119662) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 134151425392676) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413930598572) (lf 1335368))) (node (node (node (lf 84122371432583) (lf 95667712540696) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260774) (lf 936857584546742342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 8707800059272789360708) (lf 14430150867) (lf 14430150867)) (lf 1153060609204125884)) (node (node (lf 114908697059465) (lf 123155906297886) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543159) (lf 9076734907762302648328) (lf 4362543159) (lf 4362543159)) (lf 999920077649821850) (lf 3506487)) (node (node (lf 1677910025) (lf 138552693194836) (lf 1677910025) (lf 1677910025)) (node (lf 12819292319) (lf 9076689878363098628116) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 8265105214304626065460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1153051258119880742) (lf 44535388921925) (lf 44535388921925)) (lf 7315726417) (lf 15033172035))))) (node (node (node (node (node (lf 1138821) (lf 774708756708950046) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 963870381587365942) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 129754720993336) (lf 114912724082885) (lf 114912724082885)) (lf 202317388120144)) (node (node (lf 10268778629) (lf 112160387203096) (lf 10268778629) (lf 10268778629)) (node (lf 3691421747) (lf 140753058619496) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 8707908145663846449220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248936159)) (node (node (lf 114358941221000) (lf 105564659515436) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362543129) (lf 1153051256106614792) (lf 4362543129) (lf 4362543129)) (lf 6241820749) (lf 3522875)) (node (node (lf 3825410057) (lf 7895990176750040891422) (lf 3825410057) (lf 3825410057)) (node (lf 1581121) (lf 9076734914359372414996) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 3408249))) (node (node (node (lf 2483101701) (lf 6715299469142098378768) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279761125512) (lf 9298167936022699835476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854107422429315212) (lf 127557308317776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706483601589)) (node (node (lf 112709673787531) (lf 6715398552731947221016) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 1153002877594271752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 9076897071433748742214) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3416479)) (node (node (lf 99516071190675) (lf 123156980039726) (lf 99516071190675) (lf 99516071190675)) (node (lf 516147) (lf 8707908114877520871436) (lf 516147) (lf 516147)) (lf 1843423) (lf 3457353)) (node (node (lf 86441664369572064459407374) (lf 7527082324569524437036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 7674674279463350894614) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 9663963152))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 10066550806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465229) (lf 17181868148) (lf 5436465229) (lf 5436465229)) (lf 16577880279)) (node (node (lf 81605370723237347941498886) (lf 7084369463003828371480) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 114358336749576) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150809) (lf 1153056760912593012) (lf 14430150809) (lf 14430150809)) (lf 3440927)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 9002947934765865107470) (lf 1400987) (lf 1400987)) (lf 1925349) (lf 3473751)) (node (node (lf 1297089473536000016) (lf 7896071250339426730030) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 47834057990151) (lf 1153049058022850582) (lf 47834057990151) (lf 47834057990151)) (lf 8389500973) (lf 13087637548))) (node (node (node (lf 11208351879) (lf 7822284257551779889168) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 15570526312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436416017) (lf 1153049060304551992) (lf 5436416017) (lf 5436416017)) (lf 14020088513050675347548)) (node (node (lf 1140973581) (lf 9298167903037351002136) (lf 1140973581) (lf 1140973581)) (node (lf 7010591510958326464662) (lf 1153029265873731592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608356753915930) (lf 3391789)) (node (node (lf 118209782145159) (lf 13690847308) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 134150351650836) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3539297)) (node (node (lf 15369281669) (lf 7084369478396991160372) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 1153056755543883812) (lf 57729796874249) (lf 57729796874249)) (lf 7449960527) (lf 1335374)))) (node (node (node (node (lf 1138823) (lf 918841537910636588) (lf 1138823) (lf 1138823)) (node (lf 12416508069) (lf 918839882334961728) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 17181376568) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515)) (node (node (lf 1006739467) (lf 123155503644696) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 76974940848136) (lf 16308936883) (lf 16308936883)) (node (lf 14295916741) (lf 1153051260133146692) (lf 14295916741) (lf 14295916741)) (lf 140753998954686)) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 90169349013516) (lf 12953526455) (lf 12953526455)) (lf 15101305037) (lf 3440961)) (node (node (lf 10268876937) (lf 7822230222052832739358) (lf 10268876937) (lf 10268876937)) (node (lf 106115624304824) (lf 1153051256911921172) (lf 106115624304824) (lf 106115624304824)) (lf 7986798631) (lf 3506553))) (node (node (node (lf 4630618117) (lf 9297843639466133225488) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 882790748243132424) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806735) (lf 135253889826896) (lf 61028331806735) (lf 61028331806735)) (lf 134705544077493)) (node (node (lf 112711552868493) (lf 783709903281045528) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 7305586267904576503816) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 9003056057440805912656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3383707)) (node (node (lf 117108257235077) (lf 12080185396) (lf 117108257235077) (lf 117108257235077)) (node (lf 417819) (lf 8707538820807587446798) (lf 417819) (lf 417819)) (lf 1826975) (lf 3490125)) (node (node (lf 999903581552459918) (lf 8265060173910305767468) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 8707745990788493377558) (lf 55531042086981) (lf 55531042086981)) (lf 15638249700) (lf 878296495001272336))) (node (node (node (lf 1006706695) (lf 711647911196475408) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 140747555692566) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523123217) (lf 8707746009480191049784) (lf 44535523123217) (lf 44535523123217)) (lf 16577650871)) (node (node (lf 96216999387271) (lf 7527136356769936703512) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855638) (lf 17180983304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123159665344664) (lf 3195173)) (node (node (lf 118207768879251) (lf 112163071557696) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 7231799298206673846292) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 3391835)) (node (node (lf 1368227) (lf 1008901980485648430) (lf 1368227) (lf 1368227)) (node (lf 126457193447558) (lf 91270471270436) (lf 126457193447558) (lf 126457193447558)) (lf 139104127639725) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 918813494055895056) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 2097179) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329734800) (lf 7674737355146901635140) (lf 123159329734800) (lf 123159329734800)) (lf 114852565098911132447113276)) (node (node (lf 5435957263) (lf 100066161770526) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 9002902895471056437256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3457327)) (node (node (lf 7896026202252887867526) (lf 138552156323916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 7674728321559367811092) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 3342691)) (node (node (lf 125906229436549) (lf 864790089333997620) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 17181229094) (lf 1663051) (lf 1663051)) (lf 7449731119) (lf 14227767363)))) (node (node (node (node (lf 1204363) (lf 1135007169977540662) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 112155421147208) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629957) (lf 129755526299716) (lf 130306960629957) (lf 130306960629957)) (lf 1108019665060905138)) (node (node (lf 13624270987) (lf 7526983234382605828120) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8707502788712033533960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482325) (lf 8707800060372300988486) (lf 16443482325) (lf 16443482325)) (lf 17249050817)) (node (node (lf 14161436819) (lf 98967723868206) (lf 14161436819) (lf 14161436819)) (node (lf 106115288703129) (lf 114358605185036) (lf 106115288703129) (lf 106115288703129)) (lf 16980353229) (lf 3547567)) (node (node (lf 253979) (lf 9297978755151535980574) (lf 253979) (lf 253979)) (node (lf 140750441906360) (lf 91269531746326) (lf 140750441906360) (lf 140750441906360)) (lf 15638257863) (lf 3375485))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 882790748511567884) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 134155988795496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1103514964915290292)) (node (node (lf 918828891648401546) (lf 9297942723055982067736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 1153003977105915912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 9003074071839315427408) (lf 14967038151) (lf 14967038151)) (lf 3178765)) (node (node (lf 954846693886673028) (lf 117659824472116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548467) (lf 114358739402766) (lf 1548467) (lf 1548467)) (lf 15101321425) (lf 3490127)) (node (node (lf 6509813785) (lf 819750794927980590) (lf 6509813785) (lf 6509813785)) (node (lf 125908377247941) (lf 8707754997987748134934) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091) (lf 10201096216))) (node (node (node (lf 2617368583) (lf 7527055287578597376016) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 11141341222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 8707755016679445807160) (lf 53331750395977) (lf 53331750395977)) (lf 7986815033)) (node (node (lf 6420178585566483398790) (lf 1134990677303164952) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669491) (lf 8560117987306438590472) (lf 135802102669491) (lf 135802102669491)) (lf 778333) (lf 3326245)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 8707538824106122330132) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3539291)) (node (node (lf 10773132750418740527108) (lf 7896125293534955274286) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 114360215797796) (lf 57729259987013) (lf 57729259987013)) (lf 130307497500845) (lf 12886237248))) (node (node (node (lf 9740205138888510980100) (lf 9298113855443775946768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 936856485035114564) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329734800) (lf 9076689904751377694788) (lf 123159329734800) (lf 123159329734800)) (lf 141304224653501)) (node (node (lf 5435957257) (lf 10603839518) (lf 5435957257) (lf 5435957257)) (node (lf 31339772813337) (lf 8707800026287440527368) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3424565)) (node (node (lf 1677910037) (lf 16912449614) (lf 1677910037) (lf 1677910037)) (node (lf 12953575583) (lf 7674737328758622568468) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 3375473)) (node (node (lf 56628540203047) (lf 9298077846437966217268) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246155) (lf 9002947947960004640806) (lf 15772246155) (lf 15772246155)) (lf 7449976937) (lf 14362894422)))) (node (node (node (node (lf 7158066364012550996100) (lf 138551552344136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880969) (lf 1135019264605536332) (lf 15637880969) (lf 15637880969)) (node (lf 8707854109071898132676) (lf 127556637229126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852433461)) (node (node (lf 42334217707533) (lf 7084324427007554584600) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 7305577260705321746440) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416725) (lf 8707908146763358076998) (lf 16443416725) (lf 16443416725)) (lf 3162371)) (node (node (lf 29138736029701) (lf 112161863598126) (lf 29138736029701) (lf 29138736029701)) (node (lf 516157) (lf 8707754992490189996044) (lf 516157) (lf 516157)) (lf 6376054863) (lf 3293511)) (node (node (lf 1269907) (lf 963857187447881758) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 127553416003606) (lf 680003) (lf 680003)) (lf 16040911015) (lf 3473789))) (node (node (node (lf 10000375941) (lf 112159850332176) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 698140415546802196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644899552838074382) (lf 134156257230956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986896951)) (node (node (lf 25840603766799) (lf 810731501045317656) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 1153012773199069192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 8781713156148537688168) (lf 16577650839) (lf 16577650839)) (lf 3277077)) (node (node (lf 1237015) (lf 12214403126) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1153030365788028942) (lf 1564843) (lf 1564843)) (lf 17248821457) (lf 3473749)) (node (node (lf 4362280977) (lf 864786790799114286) (lf 4362280977) (lf 4362280977)) (node (lf 1026932878448541828) (lf 9002947939163911618582) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941613) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 9297969740255699828752) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 12349038648) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 8707800052675719594040) (lf 53331750395921) (lf 53331750395921)) (lf 206715971502136)) (node (node (lf 783713206245908614) (lf 963853888912998424) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 100617327796375) (lf 8560172030501967134728) (lf 100617327796375) (lf 100617327796375)) (lf 778323) (lf 3260711)) (node (node (lf 118209782145171) (lf 14227767368) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 107762072190996) (lf 12685058221) (lf 12685058221)) (lf 1990819) (lf 3440993)) (node (node (lf 11611185285) (lf 7896161322331974303790) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 135250937036836) (lf 57729259986953) (lf 57729259986953)) (lf 1067481769849749676) (lf 589891))) (node (node (node (lf 9731907719) (lf 98966247473176) (lf 9731907719) (lf 9731907719)) (node (lf 1071952929991475342) (lf 1044943975603830854) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 8781587035567761784900) (lf 16309199059) (lf 16309199059)) (lf 1153060608667254972)) (node (node (lf 114908697043081) (lf 138549069316126) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655833) (lf 8707908112678497615880) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3522871)) (node (node (lf 3825410071) (lf 123159664394326) (lf 3825410071) (lf 3825410071)) (node (lf 1564855) (lf 1153030366190682132) (lf 1564855) (lf 1564855)) (lf 16443547845) (lf 3482023)) (node (node (lf 12282355879) (lf 9298167918430513791028) (lf 12282355879) (lf 12282355879)) (node (lf 44535388872717) (lf 107764488110136) (lf 44535388872717) (lf 44535388872717)) (lf 1657385143260479568) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p26498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ee0d080b49b7311fc30b4db781220362674cce9184d36d60e88237003d36ce16381fa9b630dd41c74a9585160d22077c0ef152936be0e7859f0ac136b60e5817d059601d40fd8dab81be1ac26d4c115096a121a43bc1811049217e10c825290bb21dc42f861b10b921de30e861f10ed369e24784fc9b4b004400b80d89b4708d413d4da18916367e3ce873d8f161cf266dc66119b533a66168653185d29561d0803d0781195e2b0861109f91256298869c806715e433885db0bba00cc20d8683092a295424d863906760d1c536865704a60ac452e4a55883619c42bc8a55093618e252ac3a10ce215e4674849b0c6215442d78a5500920f02674c35f068e075412946a7808e0f02344c3c3192900ce2bc86710bb600cc43186890d06177430c85bf0bca1a9c19c8343046a09242fa85510b3a18c4319849f19d20ad26cec369071133a61798cd306161a742628ce899d71e743c4c65b0d531aa43c44ce999d636744b28cf919d234443344d9d8b5a197c3c486a90ef61802675c95112aa253449e83c3089a191464d4b4d86a219a2522c5050ccd0ec61cc83b090c713bc27d84208d4f00cc34485790ce2177430c85bf0bca2914129886306960d7c1ad81030c6618e434e8551099634942fa80d104f21a9c179822294a7221422688888d4f294c3534b1983920762529c5ad0f33253447981b511091a9e32f87870f121a9c35487990ef619a42ff8a4d92ee11344b24a458af209341a4860f055a18ca431c25306be0d6c31986390d3a15442ae84cb098a34941e588630b5a290a431cb19184e305460f80f507aa218a334c6610cd1290e675894c90c733ac4314a3f81e203dc58b4a2b830205f40c38b4c80671a1c2bc86710bb6177412083fb015e02c4127840f01521074128803309fa366c24886308067067c019855d0abe007c2a886890d061a1c51f8a2b0102088411283191a4928ae2a884f91456290c2d782248ccf19843334a4380be018c26184d09457189c5158d25044528ae27c83451a4a089402f8a2b05e21a6418e4a3f840217d2515c05f00c6130c2694a29948a06040bb8a3300be2932368c6d1145605dc51446d1830205f451f45658cc20d543344033868a18c43198489093e0a6415a86d1062a0c2c34e84c50066075e2c985ae8067067c0ce816d14ce367453b8a5314860e642b280330392075c69b83b49b3b29845208a4907c205dc67588cc8da3132c18b869c8d731ae436844958ce215e420584170d0e13f430684950c61366e30684fc9b3318b433e4d97821a04da05dc52f070a1a4205bc0b7000e02ea672c37d19c93656295864f0d1d364e31486230ac136461ab85cb0cd9363e3b187650e2506b60ce81ac9b1b0de429386990d1e166c1ae85110cfe16d409e4d858a4e36126c5c2350501362628085349b0f142c2e28cda9b0b1a646c1c3790d2136060e081bb10f135fe44781bf12ad0e5e28b867e827b19f433f860b0af2158209cc139001204f21cac397066a0e526bec047077913062dc83f887a701b41d184c10b420f4a6bdc3830d2535e62ba83ba8acf159c0ec46d787461b5a6bbc37f0d1935d61728d649ae70a4c1a44d7185160ba26b7c36106c607c21e6c3a3079935b61d081cd0092007a6b5c47d09f935a611a82529acf160c02483be8e371d6438d46cf8f2a1b3a6b2c60b0ca10f3625e83cc9ac7165c6ae46d7897a0f42159c045056604ea352c6a50dad026e0d0809a9ac3025c06c4d5f87460f326aec3a3079d356e2ce85a58b4a09f26a8c3a31aa135660ef801e9aaf10dc6aacd3f0f2d354e106859f0b461a4a6a8c5a5079d353e0e7820c9a9b18743198c0a8e631cc43d2875a9a9704a4097801e9a93155c3194d4787460f4a6a2c3a30b4a0f4a6a1c47d09411ae63c186b89a8315942b486069a7f1e9439846bf8eea1afa69ec50f08411d063ad87358f4a1d02355c6ab0e691b9e3cd86e69a77335c3ae47498eca1d223a2c6a90e8934e63a487650df934de38d87590da934d628b84269a670d6c68d4d318cbe0b1c32c4d2f8c3a0d543354d2d8dee1e2c3ce4d2b846a09f2694c5950b5d349e11a85d703c20952692c5730c6615442d74d238f32171c35387790c0d1df6355877c9a430d6c1c74d1f86360e3a668c31719a134760e881d30691346e11a82589a330fd427e4d1786c617643404d1580ca0362357c6af0df20b3a689c36719cd344667983889a1f18ec2f286929a1b07741af82529a1703540d74d09822a06b237ac79b0de9341e1d283a709f9341623d848c9a0711ec2554d0199b2181a67fc35106d6171c67a4cfd8b8e091a67dc28b19ed33e61a8896499ef08d41af834899eb1984181861d071219a4679ccd70e1933c633083570b8e180c3bb87790d5e1a9c39887990cda33be26b8cd499db06e441e4ceb910a06fc41e4ce986d20d9c4da4ac1962203c45604ce7850e0b3a672c19d02a606b23b4c5730b5d1c562bf83c08db31b3406fc7930db1037606e800f01bd1ab635687148de71ab437946a18d421da42a146ef8efe1bba671c26b0eee1bae3d286ea99c3043400f4cdf833a06ba66ec1e3044d336e301866d19b31de466bc79b0f311b0e3d286c28d931d943644cd589b610ea669c31519a30d641c74ccf86be0952666c5570a9e06740d6815502a61942665c5ef0c0933262de834709f9) (q (ReplayFast.packedGroup 6 0x3a4e086818902dd043e08782968933019c24c42b3893e0aca000c0f100010cce13586ef06653a46293868e9d1f01a47234e8d8082041a745c5511c5539f62c18e7c9a730b3c69c84aa9d1314b466f460f8c1e0a5a743c743094d3a1602183bc9d070dcc6684e818b7608fa73fc5570a8e18da6e4c023009e372273ec049078139ee25b84b109f9048e09181da9cf312746be4e778aea1dbe021876e8e9f1014396874e9ceb0a7c73a40778b1a008c07280769ceb15b40ed45bd87e616f2739c28b05d539ae2cb8dd8824739ac0914dab8b1a014c076807784c601dc6d581f89ce30dcc6694e6f80b20b140fd4e6d86be346a0a7c14f023134de01d8256876715bc58c8d37076539ae35f86d29cd301740454e678a7e11d2732c6cd03b510a634e838b0d25108e21184ed0851126613c859f1a9d124e24c84929aeb168c6ba4e6385160ad2730c54f0bb5397e1bf83489cbb144433c42d585aa05ba72dc3851cb314bc66f4e578a1e107a72ac33505e1394e01e8e4f8aea0efa71dc4f30a8138a62ba81d69bbf276c0a389b69b5b216c18188649b2313dc2104d8d8a5e06aa6c3c5290355354e0318d5e9a5f018c3cd4d1387ea026a685c34305e133f62ce8d468f4b15ec1df46cb86fa1aee2948cde838f1a641ca402b811e00ac05081c70d961aea35ec05f0316022a063c0c70d7a07e23cdc5971a8d1e4e6838e3a8f1701446d6477f8cc2361a3bac3571bbd00ce2da80328ee7073c6a9477186ae33f23b7c3a11c9d1db602d8e288acf07242b347658cc236423b1cd8d1b0919be330866e83b707240ed43b587320ed23acc2f51a25069e0cb81a683fb072c0fe41f9839607e23abc3811a151c5e3308d2e8cd7198433543c987360f22336c6610cd91bfe38b86fe8e0b1d9438247378eca1d8a397c7650e6d1c263b2872e8d6b1c2435a46a38eb21a8a38fc7590e3d16ce3bf85b28e5b1dfc39647278efe1c9a392c78b0e491bde3c586f68eab1e6c3aa47038f361c0a34fc79b0d3d1ca63cd87288e9b1e943a646f98f4a1be2365c7750d95000e3c980028b671dcc2d947558ee216ca2a1c76f0a851d4e3b6854289cf1d5c27347518ea2139a3a7c75309cd1d363a684e68e0b1d5427347038e9e139a199c70506651a7e381833280071a7c00146a38d46000a701c59d0795379e02d8e0285df0e8c1774dd98746379a106c1cf041915ae0e68dd883b315ac0ec4da9874e36a26f0c5271bc113061d284c09afb0e846be4e5186ea34821e6c06d079935be0e68d6e9af30e846bc46d780da1b5a08cc19f023108fe0e8823e87f30e941fc41f1839a07c21dec3a107790a5e0e98296890f0e9c24341ab833a06aa0d8c19d036106a60ce81a8877f0e841df43bb87420eea6cac37f1b29359e1d08d669a2f145c68b4e4f882a0efa726c343067e0ba212ec14b003d095e12b833904b9392e00b80b29c93018c723c59d1ab939161d184bb05dd390e2da85da9c2715ec7094cfb86f633ea371c7090dc5390604a80da9c7f025c06d4e3d8b3616d42b04de58b42379239dc79b0e7538ee6cd84fd022a121a71cc1cb04c607e21d9c399076507ee0e581fa9c6f166c7054dc981ca01da035c06b039e0b946e44e358936135270cc06d1c31124e24984fc9c3b165c1e7c3a300c60f3a252c05502f2042c2524de9831a3872252c2cb094a37a47014e3389361342718c5750d4d38be29385408d4f127435347018f4a1c041994e2d8b2e378a715c5570be938a61628e029c4f063c712c0390115388e1bc8cd287830e841e04e218a8e17d270fc33904f5384e1d08e129c3b12fc16e816c9b67072c6d94e1b8c260d220a4c10b029138662cb86d69c2f120427e4e158aa6155400f4e138086106c1df4e118832103427e4795897e05ba3b5c7950ed6150a707c017017138360e580531b67163c6d9407b8b6a177a03cc3830691000603c800100f5382e2da85f48d4f0e843534df19be2176a704c5710b5d381e11e83489c0b072c2c782cb03f5380e0e5859103f538062b98dff8b3216ba6fec3850a5e1a3a6fdc3a10aea0f026fcc3851bef14bc0d64df5893a04da6f9c6510b36361225cc4f3083d12d625c84b509f937c62ab86309bd719dc1a44d5180de35423c1c57f0936295238ac3a10e291ace165878287a31d6435942ef8b42018c1e842ed85da0cf41774783839637aa36ec37919a11af636e87830d7937be004800502d137b6002816a9bd7161c02c81fa87970e8c1e54de982921b7c360c7750d81379e03483ce857f078c09982bb857e0cdc15d4de589760f2a6f1c5750b5d18e61a8834d069e26a20b8c37f0d1d05b60b8801102d918d608681348bc718e42a486348bc3178c2a385e09bc30cd434a86909bbf1984285809f1b22172c1238ddd8f3e1ba63bf86e89427187430f8a129bb708bc1354dd98b0607c26ebc45519e137563058632835f0cec19a8529035d08361be83810419374e1bd82e69ba3115406185ef168907660e4802d048607626e7cd1d0692184c14b4dcd8c1618da6e5cc29185617dc6134d09833a342427e4dc98b4608326e3c3751b15371606d82370122096a6e0c35b06f20e4a6c0cd811b81370e19c833f07251c1e19987170e0d1bee3c586fa9b83223c0d988fc9aff35fc0e281c1110536fe6df81bf037221e26dfc883036623c26dec0910169) (ReplayFast.packedGroup 6 0x1440bc8148902306840ce8f98901b038451e480786760d1c12c84fb033e13bc0d0819d14d228d46b68a510486203421383a1003e073c2aa880714ae35740ec8a630d9a164402d80df03f2097c0708811018a28f2406ca510486067c0d0880d080229841d0801f0a9a0efa6b6ca3514d213ec0cf84ef034207346b6801f084e298420087e4901b067c0d0880d101e007a7ccc0fd01ad366628a83611b313dce0e28f729f2f07fc18982289f2b1bec3874f938b7213f27c8c1c310493e3e0ae8163003d3e3610382249f1708ec1404f8987420e9420f4f878a063ce27c2c6250c5615827c1c37d0a5a05940d64f818aa2151431b4f7f86fa054c0d44f7d886e3dee35587469ef314b40aa81ac9eef0df40b081a89eeb20ec7b9c1bb11e1367e23a84228fc331ec57a83d919291e661ea83e315a510c63f084310f31341628486210cde367c6824f718b6e0fe277ec07f020910c63f088f308623bf27b7c70d07113db604481ff04413c0619c833504023c0269cc201044131b6189820504410a0e295868e84ff0a0c19f827e8ecb140c76e8764886334e43f088f318da10c27a7c47b0e993ba60ff82ec99db193c7a749e986060bf44f44a7383fe393413e44e786063ba2218cced129a2424218836b0996257c264896108f61484288834f032e149c34a8eff08d625744ad83f10a0e3db44978303071229cc35684e69edb0d8433f867d0af2177c312854f0b6a1a44345837f0ca13da61c18690886333b44a6896512120d3c7b489650cc225341b587970f3a1e8436187350e7a0224265895f0a12186c0cb84c912c2148423d8705091a046c0ca813f034e12a4218895c9ed70d3c1c44d39863234e27b4cebf1e2534e669c88f29dff144429386950a8134e6179892f1a723bfa7b3c2cf0c761a4a676cced12993d961bc86991eb13d1e2888f469ec7141438b4f6186ba0de434b83929ebf12640824775845e1dd27aec48502313d6e1ba8d1e9de70d7433f47e18fc223cc6368ef29eb30d6418b83909eaf08bc062826a9e633cc43ce4ef39de6071e18d81c69e9f05641754ef39de624241ae834b12c625947a787a10e6e141428e85351eab11444ae4f5386f23d4634b83909e9f171c336850512c53d3606286f384d61bcc21d4f4986ea33427a3c69b0cfd3d16285866c8fc323cc7a38f4518da24243f087dd06f21d8c34c8d850a4e25942f2868f06ae171c31d8f4909fe143c286866d0bc2257c3ce861b0d52331432d85e305e63d2e1ac83909e9331b448489650b8e23cc2a0895d088211ac291895b0bc2142c1f887650f2e34fc1ca843b1bd206945e54e2f8d3238ba7a3c885036e258a7a2c885036620f27a1c6c90de134b669682a69e830ce419a833703fe09f434182e89e7f08bc1234f3d8a161d9279dc31304413ce61f884049e6f14942a04f358af218dc2ab85de9e67149c3494f318e7a1232797c2091ba53cb6351875298db31b44794f2b861e0e3a794c5351e4f1cdc3c74ed583ba0a3415a4c6d9daa31b44a64f0788ba14d2782c51106c6149c34a837f0cfe1a3c34885cf1e0d3bee0558f269c0308d41c1828098db3b543cc8efd18da1864265895f0c3e186c497896506be14447874c6d837220f476a87991e0a31b4497835f1c020bf449f828b01123bea793c0a5003d380660580891c013c960ee822098db3b5477e879918da3c4e265895e9e1713cc2124c6d837220f476a8efd0f323c1426489610a420dac0cb83030992258423d834d01123c4c4ad850718da3c2c38783889a730a1c69c4f0b8992258423d873d0d521234785865b0236169c31d8645032a08a449f82e30a4e1a543474c6d8a0e0c0c244829912ca178c3308c6d1db214fc3cb879d18c61d3439e83fd87fa122a791c57b07813c8637c8f1f8c8a1d6278ecd110cd53c5e10282e69e0b3b5477e8ed50f323c1478b8287063224ba78dc61b0a12196c757866a9e330e24679866c9e2f3c141798d3986de1324265896112be14840a3864508f634e278ac4f708493c4e23580af020d3c461f884029e1f1a5433e4f0d8a42051c3228d029def0d5477b46c786de14840a38645034e0b3c37d86c69e17132c32f861f12bd3c262238cca9e0f166c09e4f059daa3bfc3cc4f0389020462780c0cf04f53bfe189893e9dfb25340de89629df73bb4700c1dd045638041104ef98a4603140d34ed59dea3b5277bc2a90dee1e743354ef586b63bce1bc8d1e9a0334043334ef183ba3bb4777c67104a93bb60ee82b69dd70d6c75d4ee98c3e196a773c3f108753b9609882b89dc7019c00f4ea18a923a82770c4610efd3b5676a88849dbf01740704edd8f423b5e39b85349dab05d40db8ed51dae1e6276dc0af04b13b6628487169daf3b044b14ed586b61e62769c52919c93b461ae8eba9d670e047594ecf8b420f2a766c35b1d813b2e2a785ae9d93335c38b4ec7857a3b161a182549d870e3c19f82549d830de434c83929d7f142430d866a9c5737cc2cd8e2a9d7b1cf42454ebb86ea0e4a75cc49109f93ade0a282ce9d6b0a1c3804eb381a21aea758c31b07291bce37987389d5f1aa43ce47098e121e82756c79d1d571aa432f4ea987f213f2753c2531d4b08e42ed4ea3808e1e92750c5570bb53a7e0ff827a9d3b01b46af4e9b86e63a6618883909d2f15dc0eb4ce180ca338274ac59103f1))) (q (q (ReplayFast.packedGroup 6 0x3a527d3c3f307ea08fa7d0c36906ce26ea7cfc3490556094a7cdc28f06913e462a485450ca13e1e11b80da9efb06b466f806501b53d4e00b816e9e8f3e646fe4f4580ba363277ec095047d3bb66fe8f9901753b8e0f482569d8b14bc1c286929d3f17cc2b04e958c92158271ec0bb0bca1812704c09f1beb112479c4df1847216f26f2c4550c0537262f885bc9b570df41a44d7589ee107a6a2c5c51e89039e0ee822a8057039c0154a6194b22982063c057018d33d61bb839290231464681458b8366162a1e4c56d079102fe05f881099db0dfc6764a2f86aa28ba636c08118d929f60678efc8b4b11147c34051838a3e42012c02500a110b621685a48cc70d7c77643b3806a0eca16ac11305a916ce33185b28eab198c3aa4a398a6228e253bc05b1d290ec603683b094eb0d747a94a6d897e35d2535c3a31bc9299e1bb86ba94cb0d4467a4757833a1d5a2b5c35d1e8d01be0378d44809301242b54a6386f2360c71e868e94c314bc05d8dfd19ca166c3284a5986ee3de2101c3830be6080c6954a579ace384c1294205840a01741124a4986c204c431682b8947b07fc6e941718a4e05c251dc69d017528d619f833504a928c61bd8e9e945b054c1be82e693930d0c19b81dd04a9266e13e828101223b8a436c35f1d8a0ada42cc3511d7d105e2ec83968817102c20b84fc85a715e425242d185a60c9c168420d841a06b238fc51f08f63df42544071833e068403845918af237c22c5c1b7108d10b61ef83e514e90f2615181da83f300146ae418580ca038203bc05d1f3d01867d087ac809b0134030806303f22162026c04d145901860268a2d00ee29a40ce818500c200047098431017f28c453e83d714ed01860c28077068201841a3805d04f606745318a65147a0f6c21689c9133601fc05f886c830b01dc534802114c60614530407780ee299a0fcc005006e000203bca690ae237fc534857103ae29a42b8804d00ed039601a856f163101de1a3834104fa28b45318a5701ca01dc000803701ae16ba03bca6300b629ac0ce805d00be28f403b8a490866098c37089850e3e02041e48143115d03962c5859114b101365348a35009a298c7cd83d907ba0392026c04d03f229a251ac04d14d20014000804314c23e6c1ec81f914c51ace0de88788d6320dc090882483f3165c704404d94d201347cd8e1303f101c60e68041003d01360268df51f350136000807100de013411241f994ce0f9453040778b1a07e41318a3c809b0d040008069068e01bc13d804d14d21ac451d8fa714d6298452b8a3d14ce28d41f280768d630004034806f00da295c51e8a67146a2924532802307ce36ac6e48a6b0d62037c3598a6d0d0629c27d3c4131acd29e60238a789f4b193c1784a838b3e382a408c81115053e8e3ed81bd0ffd3e860ce87c303721f6a51cc19d1ee628e27cfc0f90001377e13184331bbe2612408c81114fd3e766df88249483067c0d08a409f33166c2fa41238ada0a8c091478b8b1e1e2a2b4c57f0ad11b6636c8b189eeb00fc0594ecb89f613bc0d080b70166010c20f40c784c6163421780c69c2b13241e54d05800a038251cc19d1a0a067451c4df594ce0f7c5314d498dd21c4227ac34109ea1a42682c831037a211a53cc19f1be9294606785f4947716747054a338b4a28ca51ccf7510d128de51b8a3b07ae28e2520c54b0a9a007a010c57b007a0082518c3db07c229d2517c1211a09218e0cf81a1074200f400f485981ae3572408c3d514f1203618c8220900f165434946d586760d041c746b99a92177235ac5711d96177a051c6b90145169651883d7145d16161a383410342067407085a51bb115a624d83ba894b16d46d740e594c2039453243ff8a9e177a1d8c19f033a12f40b541d983d2094a0c2c3d71f3503962bd802188260efa000c00114ce16b47cd40018042000406bc19f0342385202ac1df009500860108a61146a0d1c1a080010b2616642cb8a6b14ae09f453180d7145a00ec01c80e514ca218c1ff805481cb204451e80e704c6021441a40d780b606840ce83d900ee2032000ce09000101565288a41068e0cec1a08345034206740428217043e09f452e82b501ae0a7451e80e910b100860008571009200f402385af148228b41a38341034206742c285930b32165c2ca8a6b14ae09f45318a6d00a612945248021094608840c68def0582379c370871f079210cc4064021833e0d041a2819d02d605cc0c682e880030cec1a38259100e29a451a800114c201240238a41007a008402a8a6714a2076436a83d1048628b40c280e514c60f7c48440e58dae3764072418594ce28b427a8341030a0f7c5318e470b421a4a0c2ca51145a067c0ce818502ea05e47c68169149101560248a5114d228d40ec86d507a21b3406f8047148200f45168021033a0ec46f18a630b32165402a8a5714da379c2528db30582292452e818d1bdd0ec670c8e6b01cb292451e80e500a106167cc81d8800328d453488070ad210047cf824314a200ec51680211f3a0ec438c871d01be1ad40228a41007628b40cf819d000205d40bc8185149229746f7816b041e0b0425e8a571bce298a7cec3e507b23e745334f9f89de13ec1d48427146a29a4200833b068e09644854f9d9ac6298a7cdc19d08610146028817900e93e6636a83d1000135b62bb85ae8293) (ReplayFast.packedGroup 6 0x154c32850b58a42051c0d350b388b23f62740c3851d0142a60448104a093412438b509f8a2a364c33e4c478bc627ec6234a2786f23d2a4ffc5f30ca127ee4fd8a2713fd27ee30e89faa0e70c3c18a8296a06f01940b5503585ae0d226b7c5fd18610b8616e831c85af0b8416b4ac1a0e6427c4f9427595821fec3ff90ad1afe0e1429781ad0296339405d8e5b09323de46fe859b04ea33343288d6f0a92077c7ed9034963b28fc5634a91963a03d407b8a90963b2c740788ad49583370413a4657800e40da06cc007000a0362161cd070cad09d613a90ad1cb602ec6bf852f19ca12641c28f791bfa166c833819d058619442a4861306920d844f58fdb158135be7d98f98958340d46b7808700822b0281ac5af04450a7614f829d16cd3a060ce903484eb0b0c13a8d811b9f0c6c53a4a6f8a563da213ac37905860d740ce8dfd017614bc53a8e5b035a09d483383491e960b5e08990b084eb09d474042c385ae42a4856819d1bfa02ec29783851cb633940d6814b20ce373c18c8a6f12260b0c4c14a6fa15a0e1429781ad0296339405d8e5b09320ccc3ff87fb1f650cce18c81e3010e0882161c3570cc242b405d8e5b093202f42f28957124e25247d0822f14de303c5f782c30665373e1b28dcea163184c14b50a99afe0b5e4c189130b8e0de47a590a9127109d616b82dd069209d46c64e8185ae0b741a48e811b1942be0cb88fca0d7053483550ad92ae06e447e4cf386a20bd476c8cf31b3942ae1918ce29e970c547a550a98c3a42a27dfc52d1f7d27ee30d89faa153311c1948c42a143171c85050a784c62fba84fc387213d42962e38a648b0f161c2c68600a1470d443364fbb88f60eac24544f389e63eea850c61d0cd13fde14382f71fed19be1aa866e9443335c334829b8dce1a7c14d82449363137433649af935e28842e489b0935f17144d7441786c6105a84fd073060e230a845c1df211542761b18348a13707fc1898a2ca1330fcc7cc50978a2611d4212509584a616d42be85da8b5317b42d48604a127191432d5015870a067468e90150cfd424600b801101b5423e17b82cea02b173c80a43b38766100a846c51309fa10342504a278c3e289a75ac36d1d69422e058825294071854242829693d7280c4f589f294070c0c17c8a0285270a4c174508983fe0dec6955087852a0d22842c017001202d2841c6210a12048477b508186e63caa83fc12112f541f61aa8d44a0f7077c043822aa0f307340e78222a0c70cb41429062a0ef077c0588256a0eb00dc05a4d1f86ee347a168c64505a141ce181830511a540d668e90349fe30dfc7f850718bde10ea4f5c2fd13d509ce0ff8a3104fe0d0c139506da0da28c2837c1f3017a09ea836c343147941ae1488a3ca0d30d24833c2751d0141966058329180d1e263ce83050f11418e17481f304cd1ae605d8dfd199a3e62194c5790d7109b6148834884d309b41948268a0c315dc12b505f82960a5a82ec019001602d282dc1730329416618b8a74a0af0d3c1224e9f8be23a7a123c34f048d41560028136a0a70ae402282b6a0a3006c00680b2a09f0d8431685150d0141361c083929fff144c21384f7094138268268e091ffd41367048a02a097186c756504989b212aa823c5770ae60aea822c5570a9e1942821c6ff0f2107be0f782ba84e71a0c139504183a2073c13e503f9bba19a26e9c52b0d252c466038bd104862c42139c27305d109c61388dd2a07b16b44b1503b8a9e17720b0c16102b6007a81cc5131ad540de00280da9d03025474050358a2e0e5c2e69014a0673d140454eb78c8a3ada818c48509f940be3cb8ebe8b030ad42c082b8a05b01b40b74f1786fa3c5a6d5c28b1b5540ae1ab8ebea0533e9c1a44fe3807204da796c12d1fc507de0fb81f51e59409e0328168a04b0db438050238a3e34fc39a843b09ca12aa7fcc28b1ff140862f78cf0a03f1944762501d86ee337a80dc513083d3f7e3758fdea03314bc68348078b26201a80bc23504a93cbe0ab8f2ea02b37f405d852f0b363f92809c35f0c56175433d50118a561a747b4500f87ae2ba2173c28b05cd3d1602f8f44a01b06b40328cde9f0f3e1c129500b80be05a2804c34304a5401e01b808aa00b16b43025003890e13f2800c05f02dd3ffe17f88d290db07ac4364ffd86ee334a78bc1611e2d3ea61c18fa89ff70e0467b4ff982ca0baa7fbc141059d3ee629783851f713fd61a182bc9fe70d443354ff18c9e1a4a7f7c3490a5e3f027f6c34f12253fae09882ba9fd317cc6bd4fa98be617c47d44fe78b5a197a7f2cd0702793f8e0f182ba9fc308cc2f4826a9fbf3f3c1354fdd8bca18ec7624fdb831a06b27ecc5ad0c0d1c7e1f883c30e3d3f5e27584f7084d3f560e98faa9e1713a47854fd384720d2212ec15104b93f462e3822f04893f3e2f789749f9b0e1405e8e589f97067c1468cf69f6703547d94fc98d3a37f279ec4bf099d172e79e87090b953f1e17e89489f8b337c0488f7c9f8714bc6724fc199be02547be4e09860e0bf446545cb8a16172c7044fbf9f1e06b27dec5b504a93eee1fa8f7c9f731dcc0338e589c4315147104fb7869208e42fa4fb586860ce415b4fb381a6007a7d8c1ad1a1205ba30bc28f0c2d3ebe3be8710935f171c4d74fad8a1625b27d5c28d003d3ea61af8cf71a3a0a3c2b04e958c9a)) (q (ReplayFast.packedGroup 6 0x8442168a848fd7154c2a583a3074216bc21880bf225e32123dcd1450f85194e1bc87ad0ffe07048c287b9035a296467291590ca51f3e2ac8553001a006c2fa87ad0f9e32cc05a8dbb0fb61fac0e287fe8fd7291473747cf8f5a1fac2ac85530bea1f3c3ff8ecd1ea3149c3d687db00c239bc0df912f22e21ee23e7c8050706141428d85350eba335c38b87cf038a334c3ed4dbb846a0e0c2ac854b003a15741ad8dbb04b20d242ed90731ea1462e34b84169967145c20b90190d2a1a5c7d14c8587460e846428c9d07ae32ca8a9c3a507420e9c249849722a53d461ae8f50a31315642a583a5074241442108423230f145c2ee51858f5a06ec3e151838bea46060688e5aa2ff0d446a2486b88ba21aa8bdc3a3074245ec3f083d722fb0f7c56e517b87460e84637900f192945e6811875b0a6945de1e18434a2eb0c0c30e863b1d0145ce3988534a2e337f48b7cce522b145b60e187b8a033067480c4ec98a6a3b243ae516b8a2612828b4c37f0a5e06b46fe82dd07290c261848390a2cf140c3f2516586f20d22793cf270cbd407e2ac85530a5e0e1472d8ce5035a03442fa901ea2c717bc66d5161826a1282834c29720d13ce62238f38a2bf1a5c6cc515da03a1fda825d04b10b1456e2fa8ec48f2b007400a82dd0f2945662a9855d22af19448aac3851ef1454e28a84a0a2a316bc87d514f8a9615741d083a70a26128436e8632a29b0e147be4f1d86a23c72688c3551a223b628a4c7e50ffe20148a487c70faa1fac8a5c4450ec945263fb8cf50f721ffc0e187daa28f1d7429a51458fb606d43dc514388c21eb28a0c8190ab2152c1d283a7103e176c2e28a6909f9291628883a5074e291289fc51121f936ee00a800d1b760002522c19d1489203e2e285c7101d3a261bb8e88962b30845ea82431629368e1ba8da29cdf1eb40dc87c2948b14a427e47f7a2161ffa3f8c58d1cdd09ce1bf82728f6314ac27e47af8f62171c3d747d58a361faa329c52f033a341c09f87ff0fe21f540a988050fee146427f8ec50bca133c28987e5227e171422e85350eba1d8466b877d148a194c2ff47f1900a1fdc28c84ff0aa6157416086450ca244fc28987f1220620443a187450e6a335c3af8785148a14d42fe8658a27f20142ac854b0fca176c2e28c40a03f154c2ae8155203d44f61c08cdea27711443f54f898a1e3e2289cc53d09f944de2a9854b0b5d403e1f2900e9feb0d7c0ee8ff51a1944d63be85fea267077412b5131990214fc648512f8a7a14e468350fd8a4e341a80dc4f720350ffe2a283fea1f743f487d4ee58c5a3b92896c3570b8e14143364a1788ba114450b50f18a4e11d26c0c51121e1000e0cc819b000528066c0858b108d27be6bf90c9108d07f60e586090596150c37181fc93d327a450082f913dd44ae86290ad108d44a6359888f224f23f4892c1b512ad43c61ae90f0a24714ec73d420d85b60832890c5c90b8e21c288fc5930b3e08926c8c5131b22128288ec32304d5446e294837703593ede1af8cf71f6d445e75985f4a223144c21350f38e360ed2435c46308d221aa82ac01120a93efe1bb8fbea1e31a6c33e4ff386ba1a6c1c94ee585160c347724e8199d63fca531c3810a5e396c0d6814b1f651a36346911110751a36887850110861ea43d690f321e2136426b84ff09b60d74798869706f23bcc20b8d990cfa3a042e68833106e1864311883114c614ac420884522361a3431d8e951072051c17c9116a2371ea43d685e51d3e20d411780c506e21bca88cc2f50711445e32d84ab222b1d243c751138b2e0f2a888c38709b2135c86290c90a5e0e1467281ad1ef220e409f884505fa19141b384ab0e961ab437f82cf06420e22887c451108116f62e685bc9e63174c31486808c433b643108f30a1fb43f41f283df182116167478584a16b0dbc85a506b862641aa796c3191e59372611e8dc89f5b14147d643c980620f2267ac35b19e944361a3804d0b7e0cec12c5041804e2f5a4cdd04113353bc61af8ef0a10f067c843510b8f8606dc3dc486d8ae621b2884c3570cd5441e2988fa2a20b003c00280b8829f049c0a74fa39f461f0a881c7f10c362012880cc13158e0f6460e50ff801e001405950fd982a0f6460f50fb95922b0c1eb8ac4a1f30d8434050f7867a0cd415b50f5822204da877c1cd21dd36c61ac8db0a1e71414424458b8a62162a878c503107d36ae0ce8daaa1df074412a50ed8b7e01320a7c485029d35f66b383bb1afa15fc15d4b1d8a0614044b4458b9b02162c2988d811061162e2c58824951f0d847c28680947f2c7451f80f5151d43ae28b841ea1d30a341479002a1b3073486c50e7815a007a0a7c28d029d43960b68118a1c71414281896e9d7314142818870892f125c75c50e1929a071441e50df9d8a0e141e981aca1bb1414280897ca1b70cf408c50d9839e088286bc94f037a23d2763c35f1d8d1ace35990d711e21ace0e186b2a1af06dc44150d58af60eea869c28d05790a4e1bf864905254346096804aa19f000427e50cd869e0d4448a50cb813e23d272fc28b1cbd432629880511afe20ea863c551090d019e032806705cd43167b9883b037a20c27d5cd1d1f560d22861c063020943062a885450c6120360ee880ca17f14743b250bd85fa209a85dc519094d42e617f88609ea7003c7a950b78aba) (ReplayFast.packedGroup 6 0x114422e88d89cdf1cdc37e44a58502129413d40b5801e001405a4ded86ee3fca673c14705f219141b78ce69b27003c0028d929ba70a2c18682b89b7714a465946bb87021aea6dac3c3087916f611e85bc83530e0406881a89b6314bc8a64daf870209326c9c52904ba03340d54d8b86ea334a6c1cd070d1d0036064800c9ab3192c323856097db400400486bc8ca708d46c5827b1a36194c12946d98a4e1a641bc868e8c270eac20145958a561a2a126c5290d7600340d641fb8a4e14443478d070d21014e30e83031d01009e01380530db207ea124c249049a0d2203ac5950c261582027c04f01d6061c03a42c985920b145f642c797460b1c5cb4d4b812200fc0064d078b3619fc2da813c99c301a46af4cb5870a3422659c50f08d61502642c14d02ae1f1a579ce5f0ca12b6e2db809307f100360068ce094c700345314aab801a3efa547c00d151d2a6e0068fd4950b00347d54a45801a427a0b0c00d02c10976006825c946f003474f4a33801a3eca50bc00d1f51266e0068e94904700344cd44a5801a1292169c00d05a520860068f8e903f00346a5481d801a3e1240cc00d1df520560068f04902700346da480f801a36ba405c00d1b251d8e0068762827b003409e4561801a158200fc00d003d20166ae854f07f1188623d85090c411ffe01e83bc8fef171c4cb47eb802a244a3f2c00d04b209540488d588fb70de46e947d586860ce415a401b8036244a3e3c00d014e439a3dcca2b153605dc5554653801a15f42524071801a01c40004553801237b22a5c463142d0a4e00682931d3d107e32a8cb6803b435c4b6401b91d206f4483401591d206dc43d400d801a154c2a585af083e005400d801d0861003620f800d0f71006e20f84c90036194a3dcc0151f451cae39e872a8ca7149c3dc43a38a5a02fa1d0c5270d1500761d183a10a7e14f400e441f883e194c3ff441f8f8e107a3dcc6910d160dfc85b441f801a107c3dc47c7a25e00340ce87b88f2b0dfc3484653801a45b43ed400d803600341ad8379071e194c00a8ec50a5e1e540d64653801a0d6c1bc838f0636194c3fb47c38a5e01823d7cb39214e31122acc35b1eb5018634b8d82801b018422086530ffe1f1c3ea800d074e2012006c6970ca61ffc006910b083f006c05d441d85aa0d2200ac01b1d8a14bc8b7400d801a01843298474801b0c6c044854b001a00547a481f1226e08aa00ac5530a9616bc18d80890aa6152c00a800d045608a40f88e831a9d0e9e28283a59dba44b2030c3a700c240642184061874e202c20f83a50ca61ffc00d84e9083a145c40e9189103e114421885c7196a0ddc03085ef10290e9e1d391370ab245ea1d3c41f2312107c1d286530ffe03e4044910b1d12134a1d2c3a5074210841d384228ab3194c23187fe883f194c3ff841f0ab2152c2ef8c29226e16fc00d8dca8f5b090c6144653803636122aec3db07ce2b6a22bc0af084110b6284847b0242188220fc41f1042115c40e441f888a112c40c419195ce10b457940bf81a244f2030c0d119bd007605f90fc8037006c22085590aa6007477f80611f12064488b91430fc906462208eff00c23e242a5855d032244bc87e850d0fca20142e28631220633120c8c5530a960e8c1d085af017e10c2030c5590a9616fc2ed850f009a43f200ec7ff2276006e00e819100c2107c3d68fa30aa6152c1d183a10a4e1ebc2d784310036143c29d880f192e31f41eb8cac8037003400d86530a8202cc23580b88f5f144489f833b0cfd1eb620f81910ab2154c3d691171ea11eb61c2852f035a40640ce87eb22a6144c8b89148883f01840c8801d0d0e107c29e87ff1f461f6c0e2916d203e1eb220fd0191a0e29a420f880f0d2a3e8a20fd019074a0e8420f853f1f45018600e85590a9617741d390190bbe06447d1913f1dfe11ac030442d87ae2c0a1d3c5590a96461c2ef4191832210b41d38eb109a910b61d3801d0f5e10b42ac852715091ebe2ac85531da217d2329c5590a9617741d283a11a0e109c4078a68885b15642a585dd0a1e14ec4078cb8874f0e9c34b86870d32194a1d3c42d0d321ffc885801d03221a6434386830aa6152c1d183a70b5e1334261818d031615642a9854b001a17d46d881f1045506461bc801d0ab2152c1d283a1148a1ebc34c86970bba204c21687c31a0e0cec534880f083e109c07d838f22ba06448a747c38ffe144c3e387c30fca42fc4024813803a15642a585dd0ffe17948288dbb101e1f1c8b3880506ae336a407c80f1026172441147af948a1ebc8a9851521da3bca3d7ca45003a15642a9854b0746005400683a10bba32148288dbb19661ffc28684cb228243f404585af146e29a451980f10f5d36ee1d283a1222132ce2988652990b152c2a9842d1966143428985af086211b46424cb3948a1564542c5531a0e17d419d8eba948b15642a9854b0aba0e841d384e90d0e17d45228f611e920e5431981910941291629387ff0a5e442a3f5cdfd0a5e45c479e47cfa0e60d2200ec7cf0ab2154c8c1801c885b15642a99182803b10b43f587ff0ab2154c2fa8383220e08d400e855d06b60d24839838e8fd715642a985f5067606743ff91071eb61fda216c7cf0ab2154c1d180150742149c2fa8383046a3acc3f5853f0a7611ac87e833b0002013407f80fb0b7e09ec33f82552282)))) (q (q (ReplayFast.packedGroup 6 0x142c1a88d450f3e1cb440d84029fcb02ec2dc8557070a37e46fe8529033a14447c986791a1212fc248848690371164223881a9fa30d0419d81fa9f570e0c0fd4f8586a2111c2f7877e9e7706fc3db42f184f20bc275ec28b061a33b26d0cda10fdd3a7e6bb8743095138163a6902e9b430e641cf861b0a12368442c4daf8a1236ba6e6c61b0a12122a6d7c399073e0e74330861b1d7a1d4254ac3591529009e16580269b27364c64583d91941364e1f283df18f1194e32988ec9aef0e741cf870294e70dec53948bb85fa0bfc17c88ba9ab301a43cd4d4b8a5205840d6457f8a22352c33f8679066a0d842bf8dcd1d21352e20990d49a57179453747dd86f20d7428b87dc9a3b08ec04d4d07870634aa642c0d104fd082689a879e8017002c104426d801609b23eec00b0fb91f9e00587e68fe7002c3f947fb80161fea400c00b10010036005800c9737002c6a54aab8016364a547c00b1aed298e0058c84948b002c6ac4a378016341a519c00b1b5d0936005824c83f7002c0fd499b80163a7a3f2c00b0fc91f1e00587c68527002c14948638016298a410c00b1555207e0058a8e8587002c161481d801629120b0c00b02c10976005825c9033002c51b4815801628ca405c00b13351f5e0058fe48f8b002c43147bf801620823d4c00b103d1d8e005881c8ac3002c40c455f801620522adc00b101515560058762827b002c09e42c98016158200fc00b003d074602c8e04839f141428d844b1d91073624984d080a711ac77f400b80a61f5c005835b03a1014e1c38fab00a60e1c1648d1d039e07343df42c980a60e1c0e781cd05923f4480f82248593014c1c382c906c214bc1c28b9b0ab615542af90510bea0c748ab869280a71ea43e280528f7f3f4479d87be9a3b14bc6fc8ce51a3a3e1416e90509ff714342684ff78b8e3f56228850519b5028e04780a29fa302243df4fbf8b8e336a7d9c5051dba3b627d8c35f1cbd1f261c187c89f57014c3eb4fa986063c727d2c38121393e3e0f090169537145c34041e983d22a6a171c2290076088a16fc2e305be0d227c4c6710b213dce1488f5c97db062c5f64f3d8a8a0efa541c27915051306049840909813cc6282861d19d61c5a782c3bf0782104620884071b4d2c5e004800502dd194e47f8ed911f109b60cf8819221908261bd823504f608241b186531032067c136465386c60dec11a910d1ae6194a3d6c7ad162d32d62978cb49dcb06747fd41d387c2403a03ac1d300e93b6e1b08ee49be3145c798458580d2161256dc40f15b50a6e2e88df083ef0d4c14d41cb839607da75bd00d1f610c9e19390629d2b0d148744df786a642826c3c2ff1d6d360e1ab8fd098d714bc86f486d8ae221b25d1cf7321592c661b78ff6945b0d8c80a48018a5635ec2de8d588ff714ac6ac868e8fe714ac3f3c35d06f21f7634b8d8300c11f4634e8d94801b37dc0068e5a83f71a540fd47cb86c6176476d41d1a1de16fc02681d103a64592051c02d01462c623dfc7bf0fad1f167b087c50ff607143eb47c98a4e1a423e2c7c90f961f147c447cb83a207341ae825300151f1677f87cb01c6361c29f8dfd097e1f147c747cb833a3eaa3e4c0e30d2a3cf23e2c5550abe3b4c3288dfc8f6b17bc379454d86163a5215ac5290359014e2a6880100a61ed418387c50fe61f245d187d106ce131415a47c980a61efe3df87b48f8b014c3da87c50f7f06d43df47c58f96014c3da854d10020c1c1a883890e161f243e287a88f930e142ad85551d66445c72d8df70f923b143f380bd027e1f7431d85ef089a408a3f6c0af04ad1f2e02987b50a9a0da43e48eb3037e1ea23e2c053037e1ed22a6c053070e3472029ca2d0fa20bf4400836700a60ad63f685090c363c72029c4c7145a1f4417e80530aaa157c32887f30c8a15340e681d31f4a04c43e282b48a9b15342af86330f963efc63547c586be40643e28c4080a7200451687d105fa3c143f986451d021fb426587fb0a0a014c18c87ca9d03142430d8e809f0b156c2aa8eb322b53c1626487fb037a45543df4a2d9002073c0e98f050f7e28b4769815306fa0c343fd82f10f9614148ba4f0586260e1c7c28f049f4b1f443f987ed100215542a6855f0c62194417e86450c3631aa68ecfa90f692fa61439082859306741644ba386fa073c0e981651f492e6e0e781d107024172164c3851a390b1e25f84d28033006416482c717350b2616582c917d1006660682c91745002e1bc800a8027123c708400b9faa07440e9835d069213bc02685bf0d0215543b48fd50016006400981d103a60d741a4800101723ecc0e781cd044a01341ae84ef0b7e1a04009800109f603fc3c190ea9fab1f147ea505d81a209ea828d079203f15542a685ae9fab013468e83591fa940662ad854d0bb93f562a6855f0c66156c2ee8c3f0f963efe30e88009f67002c0098019016600027d5c37706ba34727d4c7fb03861f5a7d1c1831531361e29480130032361c0d6838101b53e3e3da81bf0fad3e260718f050f7d1f1640085c70f893e1604490d89ea33d447c28b7707c62db27c2c3d907ba2dba7a8ca9f153a0f54550474f832e148c3a74f3d80160064059841720b93c163eb81b90f511d3e1f8874e9df70a1c8474d77933635da773c4471dcd3a7e5198e5a9d2b07fc6b84855a242214c2e288549d07) (q (ReplayFast.packedGroup 6 0x1dc66ee8770950321140dd88fb108a11a41bb89250fde3f0c2978e5b128e02f41b68a8112e63f147be85ef012e34044bc90970b7e3f5485586029a0325cc28d84691f66334449b4a81924a396c05e896b150217bc4b94ce38aae0a5a3ecc51d0fb11a8e35187528aaf15442ab915a8fdf26043f7888c8f77119c22a8a1a864b1eec1e04003864a000a0fec32503f9072e19281ca8ea70c943a9476b864a1daa2a1c3250a851a8619286a08d470c9435147ef8fde06fc4224ccb818617bc54047ef911a1fbc4aa4b4d9c9605aa579c5ad0cb91fbe3f7884515e62d343f78a67017a143c6c286991c5e1794220897319e237044884af3908a25ac5798b4d836623ea579ca67017a361434c85e51502249477589730b962442540c5c508c21dfc3018323063e338a530c5712031293e1d4848a946f17bc0618dd683ef335c33090a3169a13740fb499f86ce26e246fc36d1df5206e7e58cfb02dd20264058ec49007146c4b947ef8fde25fa3fec51b11bd1fd61ab8ff68fdf22340e088448fd30c1479847e39f362bca3ecc51b133d1f5e1c2819d06ba1f0c34b8a6120ce386c6fe47d38c3634023e6c61d1f511f061b181fa8f770024243474786c216fc33887468f6f118c8024751846a422451885e5017a3b9a3a6c59b1f323edc14590448e8f0af40ea90568e8716b42268cca8b433bfc2358fe487a716841e941b1948a06c2355c5150ab619e21e9cd4707a619ae0348d8c8c2f368466f44f58a2a19f433c83370ba617344058a8f1b72206221fc37f0c921a4a21ac4830c2d0e7e34884f5066a1f5c27e85b70cfd0e762f783711ead0e6e34e827487331a0c51b400d870a00320d8c52b08fa0e143df8ec503623a3c26143978a36452a195c3850c9e3fe2192c3250fea0e5c3fe8399073e0e6c1ce852b06561f040cb851d086a1f641bc843f0cd6200c34b8a7b0d1e1fbc0db87b70d561d4439e848b1eb2187c3e646ab89762a02335c3250fea0e5c3fe832b0f8214740cb8daf0fde06dc26387b6887f0e5c3fe84ff0a0a1f9c401443586563a643e0432b864a1fd419587d9072e1ff40e191550f6d0cae19287f5072e1ff47448df9086a1a5c40187e90a0a146c1954435897e37f2195c3250fea0cac25f87da865f114429a432b817a0e5c3fe85e50fd20e6c1ce843f08a245ca192c397073e0e6c21a87fd0a321f8c35587d90e9a1f041bb852f1bf2339409f87d309521d1c3a1874b06560c941978cd70dfe1914167866b05e629d4401466b8cd6187466887cc8e9b1aac3ec8379032e1f8c1cb87fd0a3210d41cf839d0e8e04fc0a387d3062229d4401866110121d3431d87971ce61c5c3e647478d561f643f183970ffa146421a87bb0cc2200c34b8a75031a293a355c3970ffa06f43e083970ffa14641cf839b073a37e472d87e9027e02f425487470d56114421b47e3872e1ff428c839f07361f8c3ec881b027e12a43a386ab037a1f041cb87fd07360e7472d87e9017a14cc21b481b9d0e206a74cc397037a1ff2743c3970ffa1f8c0de87d88fc70e5c3fe8435073e0e6c3f18e8721751f8e1cb87fd0a0a200c1ae84350a061f8c3a586ff06f21a5c3ef8f591d361f043e68ce70fa53a1e1cb87fd0a0a200c1ae86450fa60de434b8e989b9b1ca48a34da1819a032400f4d8184ba37e221ac4350f6d31e60668f76903737e43e04435886a050c1f587c0886b10d40db881b03861f6240dc39b073e146425487450ebe206c29a84510fd129ee28a87e690371f0428185050fc6200c3efc52f0fb910d61cb87fc87d704fc6fc439787d61fd41cb8d850bca1f7c36c863b086a1fa240bc22f0de51f7e3ef8441072e38bc28787e308861fa221ac39f07360e7428f84351ef6129a404c39f073620223d5d11b0e4712fc36c43eb87d6407c3ef456b8a1e38ba1f5c4c507d61fbc3ef856b0e461cfc39383990736403a1f5c3eb0e7e1c9c1cc839b201e1f7a1f5c3eb072e131429287e30fde1c8c3d5869b19651c8e40d88028ad7141c1cb8399073e0e742b58d810b7e186420143eb898a1fbc1cb84c90f6e1f7c40b83eb0e461c9439d877b1036200c2b585bf1fb1206e1cc839f1b99205e3ef844f0fd10e5e1cb87d88f770e7c1cd8e9e872f0e5c40d87e2872f29ec1cb8a7b18f21f7c2d6852707320e6c1c28c6b1d0e33947bc84cb031a1eec40b82fd1892368462a4e879e76200c02987aa94f729ec3ef85ad070a31ac74380bb202a407e22687e8a033201c2d750158a4e0e641cd853f18de368464a4e878fbe396c05e85e50fd20e6c1ce844d1d0e10e469f872098d7396c7478c6a9b43201c6f14c799bf231e453dca7b0996368263ccdf9072f0e5c53d84c910061eee3ef85ad07320e6c77f86950afe31e48898c8a872f1f7c2d683990736132c3dd8eff0d2a11041f487250ef6181430385e50b7e37841cb4a7b94f61f02743c399073616b422683e89aef02bc2ec9132950f0f2c6af8545000a0efa404cd771d0d0fae1cc839b00e60faa3ddc7bb036a202253dc1b50f6d1cae7d786068807100c395848a9037206c1fd819707320e7c1cd839d0fbe116480a87b7099613243f787f50a0e14846d785ad10060fa434a87210e9a2a1c6bc8a7aa02b06d440d500f8b5a0fa240dc81b0f820fec7f2c6951dfe02ec6fe859b08e2445c2da8fe49037200c1cc839d0b8a) (ReplayFast.packedGroup 6 0x3d847de83b31f063a2405e83790b523fdc66984e29fef252c4bb89151e5711741b6851b07e2205e2f7881689c7198422e8f2b045e0d5c8968765072e1e5c4a18933050e138c8124f2b8a06240c48687738e2e17bc85b87968b533a241bc852b035a05746d08f83201a1dcc1ad9079010a077c2d443b39f7a3d841d98fbd10f211741bc8cd3112214742818ec910fd0ece7de8f61076526862f789a087673ef40db853111fe117479588ef1c460bfc47f85c508ba140c4768ff7215a07d4143861d1e621e743cf87a10c761bdc354872d0e6e1f6c153865f0a6a17942d684e120a20eca795c3791fe2179482887eb06b63caa426c84d0376070444b4f4d845e0dc41f885ef1e9942fe0e08834a17b021411250b989fe42e275cc4ff0fe63ae238dc71b0ea542e63f990e2a16f34fc2b750ad91fe42ae7fb8d4483df18bc09981ee9fef0d544764ea783ba15848998ea71fed429e8828100a14717142e488a4a01f140c80741ed8ac23a1c12c82570472204c0f682c8a0c71a5c6e041fd888e418a02cc05903f94286234910e897712f425d4ed586be3b5254ac3731529352e1be8d4a9a5b0d34696509f846a28c22a6c37b0a993e7e728823506ea44341ad8f9e83fb163c0fe508f85fe424a091c0310245214e00188529f7b3ef484781c3110d3ef622e8fbca13b11444a8508f9f7a283e228845d141d420e2e290a2933308dc11c83f88cf7146c28e8998855b37f4323864b01760e140ce836320f228b4743867b050614542dd8e7f1fa60ab412d50638bde418a83cc0ab014a3f82839cfcd1dcd418e2e48602a0c31efc0d6505d869e3672460c61d0c3623027decfbd038614c48948889110e21f47c1888105fa0da41f8851b1cb602f42f78ee70de61ce419186ad1b3941461ab877ea06315846864fbd929e1acc74fc5031236254472d851b017a371e29a85ef1d3d26f61b3836913790c261b983088f4f42c43d34da386b6420252bcfbd0be9083e6b38a5704a902a61ad82352116349c1ba8dc71b4602a42cf820f210e3ef4164502f9026094a7dec2391f790a0e7cc8282a03f14ac34184c29d5319d42e78ea88153368c10080a89347187c4d144e98ae2418225cc4e909713fc62958ff08fab1f5468650158452201c6b6500f92521c5c48b4daf83ba36ba7fccd511ff13dce12c857d0bb5057e0af8f729ff335b42cb82289adb08a46b682209d2f08a474b82209d4f15e47534e618a8a3982501c4f914053a9e75382569fef07747da8d0c9fcb141428188dc8afb09642be82529c9b35cc2e84a0394060d2216fc81305bd34b61aa89588cdf34b43374d7b8a56173c2ea8a17148a35ea6bac4eb1ae9203e4078e4c9ddf3bbc6fe4fe18f7e37e27ecc517103d3ea628d83f1088a10da7d2c81910013dde32782ec9eb314144ac4f578a02254a79dc33f1ef93bee27b90ea94273e043b444bb8976284a77bc2351f493bbe25f8df898df067c81840a998de02a400f46b18d62210a03cc23500f1344e85e88289a170c1c85c456f8a363b9a013c58f0ade009a509cec51d1e36324faca171045231e2dc88bb812e0fe245cc8b91176231a45cc8bb1171059e0b3815f003d22e618383031171279e12b8259041e342a463c8c7060a279a4f8ca1313ea186c4f845d18bae17441644c6f9a26007a246c61b09191f863f081d322fa31ba6c9cc5115b20f6462d41919b26064214dcf930535344e4098d129d4b005c2428ea89a730c640ee80811a7138f6148909c9c370cfc80688129beb14b41c08cdf035a057440a4ddd9ec223fa001c0030a6244ac77a8a009b9b179431d87da909b20ac0db884c909706dc4254be98b5a19623d3c81306911d5e22f851b1bba1cc46c445a9844a094c12b85711d4907d617b8be8800714b400183810eae3de466f81ad01a605743df853113de07d40e0888906b608d46c587e503be21fc2df8253013a02c444385031bea1cb43cf87170acf3d8444841f58a6227bc1ad82351082146c34687e503be16fc129809d016220fc2228dcd0b49000e7c1852d0482386c52c835b1d120ddc05e81ad19a60e3c09f82f3000607043d9887d110221fc1b682871ec2224423485050e2e18741aa87970f3a1e7c77b86eb0df21bdc354877d1fc20b3c16682a70b5218fc69880310b56159c35285428007090434688350f4e20e4412883706da0a1c7b088490cc21c5c30e83551e621e5c3ce8ef70c8618fc37c86f70d52047c16682a70cbe07d42d585670d9a000c35082330e01386e8aa90c89b5f1f5477782ba941b1eec34b81c682770044002813a8f77211470d8daf108a3cec76981c71df62834488894712c21eec1b382fd0b5a3dac388877d0d2a38f2506c8451e7636bc0e38ed3141a1a5477f8dfd017637e463584cb1f22166c0c5857f22a13bee6d781c71df63f9279dc955037e223277dc695082d3a7e3988ee69d3317bc6ed4e878baa173c1644ddd8a36030c3f7c5ef1dcd071e0e389808ab3172485941c79bba15640e387ee9c9714fc2114d1f86b6347a6eec5590fde21146ee8e1b9c3625526eec95506a23b4c4a383671bb9386e0dc88fa9bbb0bf41c4870d19ae2164680c4cb12f12a0617e8d9c8ab325fc6d78387108a141454087ef08d215644b98d010a363b726d7c97f12aa0714422499f86d2267a680d12d12212a064aa8a8112fd))) (q (q (ReplayFast.packedGroup 6 0x3b9c21b8199033618f42f387b30789107628f8f4e87fb223c0d281fb07fa0d446a287a30d5a171472d8eb3070a1f046fc8065083a3e1443e441d86a222bc1b48d9d14ca0bcc46488bf02b60d7c75343fd870a1f0444841fb83f6220a1cfc1970a4211ec1fe41fb83f6221c1a88d450f3e1df42e28d4883f707ec44141fd88b216b42ff41fb9122221c2af888106c6144434a867f0b7e10c433e86190b5a42cc17e8eab0ef5069644781a503fa07ec1cf889f1052233a1cfc88703f60d446a2879f0e5a1714285809f1e7222220fec88f034a07ec0fe88cf113e3acc4548e5b1e0e23420fec887111e06940fd888f1d66107443e41fb910e07ec4488695016e027c58d41fb9d660e7c0fe81fb11a907f675981fb114a22dc1b488e30bde07f43bb86eb1bc3396c05e8dda83f73acc0fd45df8bbe3cfa414c665105106964438883034a1994851850b21061e7c3be8d49a16610c220ecf8511110696443888f083a224443c887b0b9221f42938eff0d2a0e0c22087c90d1e222421885e507e2148c30187771a7e3cc421d888d034a12fc5d2441d84be10741cfc8dd03f707ec1cf45df9a9241721cfc5270a221a547e8839f0bbe18e6348868f1d16166c7cc8de10ca1107620e8891073f149c288869506c2366433e867f09a218ac1ff807b074212cc1cf441d8c72097c45c831d1c6e178420e90a318d138de29385110d2a3f4471b85df866a19f433f8f35092e18a42ef4e379fa21a5428885270d221a3c71b8f991bc312cc7c9463984be07ec2f090a318863d3420ec41d118907ee1bf85270a2207ec34a8fd11bc205c46ca86389e9b0dfc4488f4786c207ea71bc5270a223f4431ccf991c6e13447c984910cf1107634a88d5114a18e41818d9d0e221df40fe88e280c3018420e4f318a3e0fc422191768a5b14b48304f07817a111c8104eb9888e148c7a64ddda30244a23a6cddd07950ab61c280bb1bfa06748098a17055a1d32744c80b0d2509de11a820104ee421c2b04e3d86c638f2736cd5d1bb2430a71ec5d51f1d37766708d7a86f708d41bd8e3c9b87111c230882c9af716746a8827e9193232417e88d085a70b4c2d183a0813f209404f887a94f7044c0e1894f1c460eca351cf950eb1133e3228f3087670ecc08981c312ce133c4a743b382260eca267c11302ba25ac28c852f099e24c4871896f1ec61e8439b832e899f05742988a7b099d0f1e498812112d10f161e283c70d4533d629a8ccf8e82340a507c70b0dd6376a46fccf508391f0e1c2819d0cc70d8c14586628227070c089477386be36aa382c52f070a3f021d1c3a31ef9138e0a288de874708dc7d88f52872f051432288de82270704281815d0a62044c1d18e5b017a0e5c50789ef12aa460428c891b1b8e25421cbc39702ba1074271838519a6460428c815d083a396c05e8503199d0e5e0ae841d072e26021d1c6b31c460e8a1fec3fd0e090e8e0ae8f61074510762978385201a37e472d819d06ba1f0c53a90670839044e089815d0a0614c44f786b312aa460472d851912a2246c05e84451b8d044e0ae8da31c460d6c1bc81b70a061dcc42288371062146422e819d0a5e37e4806853502de1d740898cd7069241f442486971b851dce2818f610746460472d80bd0ee61464667cf070eb61d7469f8cd7201e1fbc499907d12ed1dce2818937124a25cc3b98980874706dc28183a311fe146422e8edd2155081e145837f040d04ae145862d02560af2642cfd3146f28ec34e8f46825704cc09581611b423632331cfd3040f0c2c33187630c9a081c6b849f58ac209b4148807891b302ac05281611bf120ae1a1833905710bae12c8257068608dc0ef816105d51d960ff8c84874706dc47d439792e60e5c488415d82ba1d94443415d8eca05741d983a3038220fa3b2c765105627d444488d90b9614c42b389ee91b320ac3b2888913ea43247b088d9105d27d6001887a9053234441485cb11a923662e5882490571d94298882b1ec227ba415c76500060704271423d918e08f41fc47658eca14b405f815c8bbf16dc2ef47658eca20ac43c476582ba1d94359835d0d2e3aea3b2c6b310563a0c28e8531112223643b287ea91b3057444885c51d06140c44491470a061ca466b85a50e2e02747cf887e847b08f413e48ad8196215e067801e90ab11b408147fb870614ac7b485f10ff61a3c32385f306c63a1c7c7482b90561aca429c363070608d47e5885309de013488685bf0156333c340882303d6189440c4853870608d46bd8e6d199e02ac0f589f4905720ac0db8ddc90570574298882b0cca140c0db88f708ba171428d85350eba1ca466b85a5215a02747cf484d88ba1d92415c1b70fd60e5c47b45a98206041401b80b882bb3ef40ae85a9000621340308853115a20ac46e88a1146e2362429c00300c2070442b88531d7221c41ab885510d6458c43747f58e6e1bc23e7c5ef0fe91ed675687168b5305747de90b907663d842d4891f12de259c48583570bde11447df43b3910e06dc47a415d9f7a0ecc0ae477588ba146c1f887b482bb000c2988a0100c2057485f887c82bb000c7fb887b0eea2242030c3790a5606b40ae8e89033a0d7434b8a7500c21a3c83386470f9d1dd63ba88249fef07047b0800309c720cc424839710810ece2718fbd07663d842d4892912420e5c48044e39f7a) (ReplayFast.packedGroup 6 0x3e8421f91550c5110fe1c3809f0c9237e472d80c904ba020c1c2852f201a052c3e38fb91f4204fc05e86ab0dde3dac387843f0d52278c4dd864515e6273a377c3850a5e0bcc364ccdd03c6201c6f190d0887f1c2c38786eb0d5210fa355cfa1070e27ac7b5870b0dd61be43558e9913c626ec78f89b28d57288c5058f1f13f119267d08e5b017a18a645a88e109de232a095ce5b019202f46fc852f033a145c7c18fc302c222d447083691d321bbc388838905e6214c1b0828b03c636ac829812b1f4e1e4a2dec12711f9168e6e484f50d5618a42f98a8e8b0318b4796443f9d32288c50582fd21261864796423f8b9a08fa1fece8b087d0e662f78de0840f108c21283b907ea007a093c36b03460e1c04f8fed024e44a41cc843512720c0c3d9870f0d520ff41034399870e068c894836b124e0e642c089391d7a252427789748b030e64117836b0b0225241b58a811fbe1c2a2c0cff10bca283c3a844358b0217342e98fa5148a189421a45818a2e43e46e48fd90c5617cc400412786d6068c1c3809f225225fc29081271292051c7e386451ed61c2c38686f90e6a1b9c67382cf1a0624e4196828512f6413c09887471b31153606285ef216a3d0c6ed4127870e068c894851706fe049c364893906c20a2c186854d0196033c3188dd30b02082e3128649103235c42de820b0ec515361b081ff0b461532364c97f0a420e1c0d1912906d61ecc38586c30d92069c09f831310151b261818387225202f41898273181d049e4bf8521070e068c894836b124e215449c8361061a022441489750bde376c37886c9034e04fc093819490ab249c1b58fed0ea21c2c37588291f9e376a414c927073303144ba43459be2145c2f885f30732206440e855b08fe36e43438a9b09420d14205480b947a0cdc04481ff1dd208a411085770c911a1619c8a308c93145c1cc85bd1015168e1cc827e883b027420e42e790521532093c37f0a2e04c4093830d05ce39cc2d18649073220a4243867f103e1a141f98cc890a70c0c46148298b9a174c40548238b5a1134303461388b2184a40dc387224d177e1a785de8ff731b411b86308fab0cf43e0c343051e12923bdc0c9011218c40ca46b983521232331c35105ea07dc7b7409f813e25b2277c22f0bde09ac377871115010cc62f78a0e84ef0c6413b81271da9053e0a78276854b1fbc6aa907c813f027c4ab41eb86c608d412a8d1b07063f2c0f588230be617c450b84ef103d027e017809f054a0cc42e28982835306a4068814b02a2158420e437b81120dea246c69d03d90cc6198918111fa02241bd869d13060d442858d450f2e1e7c3618d3f0e5a25244ba85231e72027420e80bd216a3b9c695897e86f7080c18981ff1ad90cc64c189271f0a25d2152c09f054901f603e801e854b1a744d785e1188507b629783850d71027e198802f013e460447e8383001612340f68383001612344298939001625241b182350706280c3fd852b06f6075415283fd8c3e131c4bd42a5850e0d3415282a686f70d8c6b49017014a16fc0268ea8854b1bd43c3820683db0e0c4bf81ed12723f2c13bc23507f907b60058949070608d41b1828719ce1b1c37e80bd0e92380413d8f0d0be617c44bd88550ab6145471e8277094a1a02005c383046a0d8c00580cf04da0dec6b981ed041617cc68342838ac20a0a04fc363005e249c04f894905fa25d42f782a51272167e04481dd06322034604859f14ad0a961a687510e1634fc37c82a512fe455447e8523064f03143f742a58a3e339c3f78fcd11f9081e81e865e813f249c1b1837f12ea027c49c830d0cc6081c538409f8bde0dfc1a683030ea21c2c38687110dd61bd43be8f090b4e02241898a5d013e30241158195181e1a0c0ea811b064e0a92198c02f12ea244c198877a883b02240804331a30223f41b590af0b92206c49c833112920bf43ea8f6a866317241f88ebd061a3b6c4bf897b0a0e1f043bb8779083a1b9c198905703aa3db23e0c5c90f81206e1b585c90f661f56388877d0f8342cc4b147b386063daa3bdc44707e21dec29791551cb6339405e8fa112fe244c493851f102d1dee3bd89128e731fbc1a687390d5a1d423bdc9271d7223f23a8c3031b3918c6093812d003d123611a89eb1f960ff669c9030875f0c4c83642df948a10d2141c1dd06321f52103c207051608e4778409f829a055c83d82df045100be447802f0506221c2aa8699112217146e085e1016e027c5944283875e00bc4478ecd07fa22842aa8d8506f21b6434c85e111ba191c26285c711b6186c66285e30c620d642a38ebb05050ff62aa85e121461a6476084c506b2178c44888c119890ebe017888f1d9a00bc44783af078b3acc6c286d90d32166c74591690ca10ebe017888f110e0ebc36c86990cca1784851888908623b3c65283c311190ebe2aa889083f711ec24641a588f638120c8c191086106661b487cc805f221c441888f034a0ff40fd8e5b1bf202f409f83850f8222444448dc3005e222c0cc84c50f7506661a88d450f2e34fc72d80bd1bf201941c2819d0946147c77385e51d8a0d446a287971a7e3e1443e881b10fe0b841018751060618746b28c0a805f171428583511a8a1e7c3968f111e7200bc3cb86610c360ebc0cc87bb1f0622041b3819b85fa3c720ccc7351a7e0fc428f841d1a06)) (q (ReplayFast.packedGroup 6 0x174603080c288a724ec3e7893285c708a417186bc84d3195c73440c390fe070441b406180c209a406142c587a633f476242698ef6396c7dc8df901920ccc12e423f9cb614bc1c28efd20ce333476240c3870a334c11f80510186018211ccd9902620d7c16240c386be030c09891550a6208e413482c5863236ba134c35f0d3a08e2061d1550f7614641af881b0472030c430886510ce19142288d890eb61cd41f58810818714c434e851912a62544234893d01861d5c2f78d890c8a112c4a7875b08a61bc43c78d1704d218641629092847f018411f838519a108fe030805107460d8440d883b12a2030c3974061870a01440308cd3110608fc2e8835f0a6208e434e8d7714f51f8e05791328ba30e1466985d0847f0e146698883070a334c3f18a7b1cb603246fc852f070a067442983a306c22004827823f1cbd214e3f18a7b1cb603246fc852f070a06741d183610a2e200414583fd02b640a480148018a2e0d84806819d162e3adc7d38a848fc73ff41958e5b017a1cbe4a88907127a191e2f784510a360db474c844b0de11746298815d1aee1a742e843a392b225443e7890680c343242978385033a018400183a280c30184323884910661f3c420464783821606429889088a7114c061902284730e140ce80bb1bfa3e642cd82390fc5112e39b872f19aa14d2191c849225a20ca156c51b089614d2028c051122e01441b482ad22aa3f0c72d8df9017a04fc49989371256114428d8322855b0144156439985fa20020d8c3b9076e06c2156c1c310fd0a0e1b282ac822727dc08988c480a3014414183990ef62464490851b22aa396c6fc8925019204fc12e86450c8e11442c08923199e3622323c3870a6212321ccc1c310f90a0e02883850a5e0e648aa8fc31cb637e480680c9029618c432382831bf204fc72d80bd09de1464364890d121611442818dc68d93146445a86c908ba259a323c3991bf2052c2978385201a1f1c72d80c904ba3f0c7dc8646864717bc17e864520461c2c3ad8d9d0a6a0c8c379c4db0de51b2628c834f116a250c3228a810e161c4c39a87370956136429a44ef86d225cc4a384ef1221191e04183190d910e661cc815d14f6221c446850308ba146429a875b1a7e396c44480bd0fdd0e663238399038622243fe88b51aee21ea45ac5ef08a20da41178e5b017a3a6437986f109b63b5a1ccc64706d20cac6bb81c31102222443d82fd20ba1c2c3758398905311444b84647870a0e1c0ce85310d3a02ec6fe859b0c8e070c4488e8b10a619441458fb68c8f0e1c298869d0ba220a40e188528ba302bc6fe80bb0b36191c2e89132914b0214083477b9efe0c340a98c790ef5228644388890a062156222853490a721ec3e788889053070c44847fd8a321ff2195c30b0655206e145830d103501460e280511069206e6d581531e2e39046c648018c8a3a02028c1c5070e0144346880100061eec28c88411f8637e472d8839027e02f4405c4510bde19148bc480180a20da47e18e5b108220cc41c80bd09df0d3c27743a3874637e23ebcedd21051f0e31a8749807e00e408042a7854e075411585a70cbd0ab60ce8385017637f472d82ad1bf11d1e30e865b0f0a1e1c39a8cd720911bbe1b88ef88d5f339c82190928d57298c09487c68ce70d543308a208c93031474c41a58a120692314d03f048907de0fb870c8c470cdc72a4173801200140b942eb888e4142156d0672069049e0038d04813f049c156918b024e0ab42ec87cb046e188c1c2809f02ea41dc29684d285bf02ac771400d82660032156c2eb05be049c156862885bf049c04f817505d618a43e183850a5e07741b18e5b1bf2403416f9133139209545cd856113320af43398cb485bf396c064852f03ba173c2ea86710cea0fe465a8eb71b420b7c52280851d0e447c76246298c46418c0934623813e174e0ba91288b9b001409a42eb824e418c175809f2302449a175c95705d624e220bc99909f90bae20b809f06020d341758fa1124e23f40ce8d9d0e161be42e6851512920a1c6c3897f070a14bc72d8df908fa1ec4463813f1ecd173604f830102ea0c7409c907f16b90bae4ab896d013e05d456085cd124e24e41758369069a0e22175c1270e221df44ba85ef088e180c2df88fd06c60dfc2e9907902ca193c4f382ea8ba71c2c69f88fd12ea25fc28f85ef20e51736892809e882f06d404fc09f0b9a049c20b869712ad027e0939063013d173631486230b9a049c1b185d9015e346c7d08d170c323f1c447894912ea249c2f7915512fe396c32280bd0cb6174c3c28d9d0dd64472314c6230b9a049c1b180af0bb2346c47e81270bb202bc7e38975124e03142f786288c47188c7e1888e8c47049c2e680af0bb223f44ba800b124e17bc06286290606188a314c8fd06d6049c2e98d9d069a188e89989388ba7049c1b1870b0dd609ac11682588b9b0e1c04f429181963e2a094c29102523c0a2decc6f0f8d168e3e38206824f3d8409344f58e921e0221fc0890626127c0ca4127824e255a198c7d71cb50c8619086ae85cf168c27a85cd0ba6188c40c8a8e824f244c173918105ce049c7f68e5b124e25d405e8369060e0cc46ce42e79036049a095c44d1b69049e093812b230223f2105c517061a082c17390f884170d841c1862b041504ae1c3809f1fda16f472d80bd0256) (ReplayFast.packedGroup 6 0x25da222cfc3129e2504198829112dd0e966fc813f1cb602f41d283b3121a1b2449043b3888a0fc429a875b1a7e1cd421d8fdd10210e96028838712160e9438987370a9614d21d2c353123e253c4a082f51b39044e08985010a66437448783a50d1a0cc415f43a58a02437426b84ff09b625c48c0852f1cb61f9c1d980bd1eae0da440b4113822645542a6884312f20afc28c833112fa243c23483a48a9b044c6fc813f22aa3f0c2a681c721420c8a1d3c833106a20e41b68dda8647146403a85350eb61d7439a8cd710220c8c1d38fb30c8a252a2a6cdf9027e01d43ef84f50f761464113864510221d2c3a286ff0ebe1d6429a8469107513d641b81c51259133e4ac81c51091114e17c90928227044c52c84358a6213321c4c51910150a4617c84ce84173b1474590688227460472d8fc322aa02f4089872f1235044e0988051069a044c1b4830304760e240f1cd8f0a6904c628c88028227240449089190226146c1b385351b1e1eca03ac1e30a0601d41058131052210d446281b70fb910d6298915f22510a46280859f036e222a105ca7b110d04c603a81e30a0a04c4105868d03821f7c448420b853201d421a4131853201d44649181219101d60f185010a0a0a64098868d037601d402890c511fe457c47c40759b1601d4098c1e3053204c4229805110a6082c14886dd03c614cc26c84d71eb223c48278edb0b7e24f421885ad028e191430384f509550a4686e82911ead082e0f185330a0214142988387037a006c47f88f9069e413c76d85bf11de10c42d6872b150104c60f18f4904163d5c0988f588417078c8c085010a0a06f447f813111f1078e71181e30416432221ad1811191082e14c81e31192388c2988ddc83c7082c0f1829906df4604028420b84160a641b788530a32114c21884630a6a1d843be85ad0c0a17bc47b436f8a62388c00d81e3041614c4218836f11ee146c2e888ff086a04c4266436f8862118c298836f11f6133428c81310ba223fa1b7c08906320e0c29584c71ff211b46be90a914fa1f840658631100e1f8a15fc1c512a5089e49e81c51071078e71182990ef6388c03ac531218a3f0c43183831ef23cb403a869d1f9202ec096c60b13fd01d643180870632078c796812d1bf214bc1c186250c5620647628ccd00ea29b4113420b8346388c1058531057e006a199cceb22110afe0de8959225a1e8439b851d0c25082e29881a30522006c89481bd05320afc10589531db624f41b7854d0666114a2a6c1a3052206f429891290416254c09890c484170a6410584530a62068c148801b037a14742a6875b0c27427429a454d86e21bac252c64912a10cce2a68950841714c40d1829100360afc0de91290a3a0ccc86b820b127a427478687411b110cce0d190c50a6244a40de851d08ba36243ad81e50e6a3c3449e42bf83460a440de85312252147414c83a312aa131c21a895321ae172422e8d890eba1ca44a883f10c2610c2148c29914ea1a5c18b8ed111910a3627d90288477118c7aa41e586320a2c0ff906b1e5e0ccc00f80cb047628c2098c319026218b48278a49057e3fac415833d051e0a340f28819094a0a4442b48e3a25a252a205c5bf009a102a46fc61b12a52376247840a8573062c6fc407586c214bc1c0880700ea0ae23e0c3831f960d7c05787c1221a01e23e0c35f046a02bc46d81d904b215f43e0801e91b708ec06583f5014e026a3e0c0cf0f811f6628c87d891ab369481b48cf8b8a3ce2465d01b094113ae2758f148ec72c5c6fc42b987020674703876305711ec6297901c836311f40ce85130f620fcc0d841d9846a0d7c0ec406d80da0b12464c05111911f5e22e87d69193388c35948c58a0a2242184c3590611230647d81b7111922fe48889810f9e25ca45ec6011a1e1962436c4630861219e48285d1127d2186691912c8fa7118c2d688e911f2171c3e9407d810601f2429ce2307451dc611787712259206e048801e8fbb141447f475782063b7c083459f8a0223e21d1c75700a21dec1d181bd11f60e8c2cf81bd11fe23dc1a881bd1f0a17bc3e790d71faa1f74474459f874606f41b086b3098e23e435981bd11ee146c22885ef1b121d9c75e86ad11de0bf482e859f11d10e8e4aa881b0d660e8c18c80891e4a0774115886d1bfd206e478851d0d66131c7ab8951018a114429a875b1d7a34fc39787ef1aee435a400c5ad08611f8e82385ae8fbb16fc3f1477b80a243123abc453122d1b8e0448f2488a7388c22945d18a0a44b42318edc88a7014447581bd12350ece280892282271144490406188a22612028c06100a2245c7fe891a80c30144030811308a624b40f686971a3e396c05e8fc312660ecc4fb89ed1e5626a21d9c4510a3614143e78dc7134d044e03086e31cb602f4229815d0766044c34b88de8767057428283b3117e1ff445e8e831b8d114e2e886e31bf204fc72d80bd0a5e01843ee845306b6175c499893b126e146c2f784510a0a14d43ad90812046191449545d79cb6032429783851f0614b47dc9077010a077c2eb90190449114e03086e30a5e1f7422946e380c2014449645d18dc617440308051125a0d6c7e18df902960e14297900d1cb60674382865706921e9c67146e38ba20184028892d0662114a1d3c519120624ec23483a688a7114c48146158c2a0a5a2a1c6e30a85))))) (q (q (q (ReplayFast.packedGroup 6 0x56405e88f7065e1ecc1b388ef075e1d6c15643af9a7e3ea42b785e51fe206241e18430865f1c4c39b82ac8037006c14b429d92963b644a2401b81aa06f414e801a8647078c3a8401b8a62035400d81bd0f7a0fec0ac80bd11ee114419184db09b214042cf84c7031210c41e185ad086e1ccc69f87250e8a1ddc1f683e9094e208c0148d41076a190431e85c10e350c8e19781bd01aa23dc22884c700ea035408981bd060614c400d88f91b12187c3af87670d521ab43d9905d06ce23ac19188ee865f06f406a88f701aa06242288531003606f403a811302b20c0c16187610ebe1d9c393877d0d521ab47b5905d06ce23ac47780cb019e0c8c30c861f11f21ea4355843110460f0c2d685bf07d20ea47ff43238cbe169c0448f9682b303540ac90c4852f03548624159865e0c8c06a85310036056486b851d08ba140c29a875d0e52172414b895082b30cbc191853101aa006c0ac82e7923608bc1b8851d213a25442f782d7018a1bca0acc32f064601d406a81130a62006c28e8159086217444ac84c703120b9c1c4cce7208613ba173c2e712790c8e06a832f11e10b9e19182e6868b140c47a433188a22432197c32f01aa435c0de8531003623dc22e85c90a060b0c1f8875d0e521074202432f865e14c406a801b00ea044c21881bd11ee23ac1a787511f5e1d0a197c1bd01aa056447b834501aa01d4198853308620f0c26c84d702b20fec0de87bd0226122418185ad07121c843bb878507da0fa4302865f0cba00a46a085eb0bce1824197438988620f0c39a90bb0952191409f83af11dd0cc603a80d5022614c400d8159086212241988345898e0622198c46307f606f43de85190a6a1d843af87270efa1aa447b83c3060616b44118af30c0a0fa41f685c30b82162431e8029065f43cc3a94323862609ca16bc37105861fd432442c38a360cba156c51b10a90a7628d88f6852f10742d24159853a147414b8f570c260a7414b853101aa006c3ad86eb02b2246c1b884a482b30a5c06a875f0d5201d408989530c3e14c421884cd0b5a197c32c82f305f218ec49e81591dd10a7606a88f1052f03540de859f11f2035403a8113037a187c181843111ee16b479382ac8227044c496418991f606f44aa4113837a23b206ac3890a5e062406a833114b20c8c1c282970a6211cc4358fc300a2044c87180b705723f6c54882f90b950a5e06a838914b20c8c0c480b7066214c4431847310d6044c0438a3e822701d427f40d58712062406a853110d60b5a06ac0d500a214c41c48189022611bc29783851fb601d44358c03052e012424d849d053a2f5a14bc113098e14c403a8389031211bc19180b710d60b0c1e98296858714bc1c28fdb1806396c15c8ec51d1e3f0c51f8c1d13d20f0c6d640d58226062415c8e5b0a5e0e147ed84c70586034c28a819d01aa123c24d84fd07f241142db8681066e426a06ac113098e396c06a82c503120e244358297898e3f0c7c88344831337e40898513070a14bc1c4819d0a62062414b84f31f8a13f424b848f08ea364214bc2971bf2062429783851fb6044c15c8a590712396c7e183310a2601d4298886308ea0ee41618ccd1f2237542ee88ca85873b1413c8e96852f044c263829708d20b0a14bc297071214c416bc4750d3a30c2161c389214212541618075052e0d941c48df9070a067416b8fee892b01d41c48323052e0b0c34685190226396c29a80d301aa1d6c3d487351bf218ec289813f02a609742558f91077211e46ea84a085870a5c161444582a6417a161c4951bf90a5e1c490a11bf20e2414b83d3022601d4298815305ae41147c8855b0a260e14297819d09e63df4161859b088a02ea2adc86307720d1629882b921c211d469487e0852f044c1c480750a6237f476283850a5e37e47e1814b068a3df4745829708890d166fe8ec50a26218c2f985f1025e0ee42ad8345094219dc23a8efa8a9b0a444a144ff8d1a146441b8ec9109113be17c864515e511161fa819d19be3f1404a8deb212d0e2608983891cb6131c05e8fc3088a13bc19888be89df13bc4aa444582260e24263918112490e268c08df909fe014409f8fc3071211142a6833121c6152c2e5c5191d92252a2a6c9050d9224f2222c38923023f0c48c4389a302396c6fc84ff00a204fc05e8fc30a9a111419890e305220e244bb4445888a1cba2a6d1811cb637e4028813f017a1534198829112511536222891a89ff14646fc8e5b0192097404183850a5e40348c0805102961f1c27f8505020e110476444ff89fe46047e189190a32252c48289430fbe22d449e44ffa30201441488fc32302396c05e8df9027e0144222851909fe1cbc198897712ca08ec17c86450bde2bcc225878e89ff24a43ef891a888b0d342228901121a191454085ef08a2408c38544539e421c2a222c3670c8a1a8c3d943a59dae1bf2191c7bb0662071a113c61f08a5044e1d28227121e044c4b4884312e20afc2e5833112f9089e6fc813f22aa3f0c1d28113163a089c19881c70a960c8a113d15502623f0c11387bb1bf204fc322854b19e90ece29a8e6f059d0e961d291811f86044c4b4890f124625141d98970874b46048aa8fc302262c741d28925128e25ac488897307670db41178e5b017a1dd21d2c1311bf204fc72d80bd00a23f0c1d28445076625444a183310522) (q (ReplayFast.packedGroup 6 0x140c00d853506621d8447f877d026223ac78485a701120c640734131870607647e581eb115a16fc2ea87d5009a33da030c01b035200742a580611d3e253a030c01b22aa37e409f8e5b017a3f0c00e854b035201841a2813103c625cc39c892483c70c0c281834d06a6078c6ce4353923219141d2875882b3118c7d9401d86ba0d4c1fd801d075e254433d88f1213a246c2f780c502b2141422587a10e2d05661d7909d06a623c44a8835d07f60074282892d07460f4c3ad815887a7246c06285ef1a7e04ac4a643af86ba0d4c1fd801d0a0a06f447583690f9a0fec00d801d06a20d4c0de88f706ba23ac2f78fd50b7e02bc89988ec86bb0d4c1fd801b003a1f0408d843106ba073c4a8435d886206f40e788f686a70fec1a2c01b003a199429886b88663142c3eb42078a26081a188c5130b45099e1b482668257147c09541fb8a1207ea169c55105a50ab628182ac852f0d3414b42e986321b8a153c34d0ea1076605581d884df067477b41e79fca00ba0ddc2991191045e08b8614830b05d453d40d5833e3a9202ac6950afd007600d853101aa046c02a801d129e06a41a6891f22aa396c09889670a9602f43a885ef025d015600d811b00aa34b44ac81bd11fe06a44bb89290a3611442f78fc31cb6252c05e8297025f112c3894055803602bc2ec83631a2e346c30c8055025e14740de891b12a242741b885ef018a06ec22586f10f1e022408087cb086208b404a85ad04de0614698843f127906ee7ab895305861d6c3ae8d3f0e7610ec1f784e5149e34d2097c01b023601542ec80af06c6346c47888eb11ee0d343a887110efa1d0c21840558036176405783631a36345c0978e5b1bf20324066825d0f520ee40418054825f39fc1c28f8122aa3f0c29785f51aca1a4a08dc0610225035600d829900c2435c6bb8959037a23fa030c1a900a1006e00d83af00c2035403a89031216243448a81e720f90356281890a8037018400d891500ea240c48481cf1219006e030801b023601d448180d511d2144c484835d0fe61a5c4888e9b07122412094c717106d018606a8431025e1994094806101aa06ec1a242118f5a2f5a097c01b0252035418d8a75054d04a606a8431003602241d780610a3a046c03a8311025e17442638089063608ac11085990b5e15c42ba84630a6201bc4c08389129604a4636910108da25dc3e383c3162904be03a801b02360de418d838f066e0354024833106f215dc1088d2903ae07c417487db00120014097905a8663131c114806f21f50c462e8893a80c30c44030801b01aa10c418d8a75054e171c896861d06621e743cf81c70d521df41a943318a321742030c33100360c6c08d80d51d621a5c3ee808906220f4c03081d50456169c218846310c10186896879f0dd2360c26389870a32018476443d38662006c7588697023603544c48eb10d2e10c41e985ad08c61f7428c85350ec21df44d086048663006c758837906360e3c7a0811b01aa1a5c3ee831108620cc426387d90ba10cc64cb843106620f4e26389a48663118c28c8f2909dd0c4606a807511d9046e08d890f02360f4c1d783110a3a046c48a83311f650f4e03a890286230354474811b81aa0c4447c81bb0236210c188c0d508620f4c188850101aa06ec3e988fe87a70c4408d839f907a01d441b8849039e21021a2c831109214742e843118622035421843118236006c06a85310622119434b84cd0fe6145c23b80b7164a06ec86543118036140408d80d500ea10d41bc86970fe614ac28b868f10d618ec418851d0a6a1d7c35488370c3e2fa2153c8ff0376212208dc31106ae006c1bc83af0236035418d8089071e0cdc67683450c3a3d8c3ce86f70d520a9c1cf851d10cd0e7e7b1879f0efa1e74354861d06f20e3c19b8ced0fee0d4c2184345862201d41cf851d06890e7e188850501aa01d489687a10e6e0b0c4c643538b5a118c32c8dcd0bfd0c4608d801b0622035400d83af00ea24ec47f90dd063602241cf83530eba1d7c37a83d30d520a9c1f4c61f12f90f4e66b88e2873f1474436853486230c44676833721010a9e17c8287054d0cbe4c0897d065e252a16bc6610c360e7a08dc3af02360fec2f0850301aa01d416b83d3032e14742e483e908ba213429a89810eba11ec2f1861f15121c0c1f8897687d321344be43d387a6146447d43d3909a23fa16bc2d70a3a213449d42d7932214644268992823703541d7807507a60fa428e90dd023625f44148ec8823703541d7807507a60fa428e811b13023ecc22889728237035400d83af00ea0f4c1f4832f07da42041888eb11e82022428e90dd05ae3b2431084410236041c0ca809d14c61dc448f42d7a1020c447588f4121ba24a416b897687db43744a585cb08a215321f4c8fb11fe14642e888f287a7437449d893506ae3afc3d08737058624ca1d7cdcf00350d162e8892e865f187c17c86ae85cf187c7dd429786ce44620f3c7a10e6e0b0a00dc01b052d0566478851d0a69006e00d80d511e2241c0ac82e68313022418981ff1ada17cc19741598036056406780cb031224f4044831320d607fc00f822103ce35b4149832e8313006c0ac909d01aa23c428e8075125a02f414382f90d8e062426389530c3e36243af86a91002197a094c14d02510cbe3268a72803706f400d80d511ea23a41a2807511da) (ReplayFast.packedGroup 6 0xb3200ac453052d002e3548fe68007006c00a8531018a01d4005819d00a23b948c08cfb051e000c06180c500ea002c00d80bf00a1002e00a853101ce002c89440e7802a4312062c01b002a0314028918109e9031600d8015022502fe11a835f070602fa061c69d1f9227fc05d40bf833a3e6c1af81dd04063a1c80b401d84060b2200dc0150a62030c00d8175030a070c86491290a5e02fc6fc8e5b213a0c1448d8951017a146c2f7844b0f1e03144aa8165003a1cba062c0150036070c0ba85312252432429780bf123625442f7909d0a36396c05e844b0f021bf41cb80e71279006e0618299002a14c400d800b225214bc09780bf1bf2396c446887d017a059445c80c5069a367444487130a3611442f7844a818b005400d800b1105006e00a8531219244ac7e191551bf21eec09f801b038a0c0c41c828706ce191416786fb0e1e0a5a00dc0150a6244ac86491550f7614646fc814b027e030c00d83631cb60e142978fc3053224f4143864505f203140948515145a045c68b860f04de056208bc93d2192006c1b18531225628e40a780d304de183c08b811a829f20ec4a7891b08be140c1b683b282530afc42140c58c8a340c88a8226803b0d8c2ec801d0189039e00a895101ce17942f787651235039e3db894c818b197c2d6894c8187031406180150a621fa431d8fc9018a3d8c3d087370252030a062c0c3038600544ac40c3818a030c28280150a624324894918110fa066446881cf1199030e00a800b0186000c06287bb002a002c298912b1f86039c0e282911071039e148893c818b224400a800b099d030e00a85310036224406180c51bba006c7b187a30d5a0a9c43e40c58186006c00a85311bba006c4488015113e22a43e788d08187006c8648015818a030c005814f230200543e0815d002a0314061814f015e08d41ad82590b7e462c8c0800b01ce0ab428283550cda34ec09440e7818a030c0a78015015e039c886835b06f208d41a4828504a6075412c85bf2316002c462889111020be41aa861d0cdd039e1bc80e6802b3d8400a415d82ba21fa00ac0c3018a46040058015055a44b43d08737037a04a628282c3025106f606280c32302002c156912d0f421cdc28281e28187030c00180c5037a0d6c0ce80790a5e0de46fc900d04763942061c01b00ea030c0628379037a06742978df9201a07041ad80031ca201e411dcd1f05a907067b0823b03820e7a11dc01b1ec222447b187a10e6e23140f1c2c3111106f60628531037a394418d8a00837b006c2c540e78406039a0ddc30f1e8242020dbc1ff052506a62d6868881cf08d41ad8d33221a3932062cf61018a05d40dd80e700a205760db88ec81cf039c28280c5060a3d8c30e879d0f421aa439b865f058616b44ae4129836e23da073c0e7018a06140948981125206a47c185d71cb625dc4a58915017a191a073c15d04761414073415d818a24a40d4897708a217bc28c8e5b017a112c3c087b712c904a606281c1109214140ae8051018a05d40dd8e5b017a04a43f481bd0f2e18ec0e386eb1d8a000c7c185e5074d06f688784fe82bb0574062817503760704425415d818a05740e085051ec61e8439b81b70586213a0aec15d038203120aec0c5036e2142062c323018a0d4c0ae814f03c6175c446415d8646000c1a980c502ba11a446281c70a3206f4028415d86a603140288323105e000c0e3835b0522420441341599bf2052c297900d1cb60674382865706921e9c2ab8444818b0d4c43e835d06a62314191815d0b16053c057910d1ec61e5c3d08d3f0e6e0dbc460852b018a21e428e888b02b210c2062c58b029e40e41f780c5058623da062c51d11120314228907086df14644368ec886bb0ab41a9cef50647006c19143458b320bb2198c05f02d50c9e46384fc8647160443e42ad83522242090c883024224b212ec25d035504860908952841f354c6af81eb80d204020f3cf7b0879078e1b781e30a0a199428c800b111211440de41e3825e002c448412f8016053c3ef918110fa396c05e85191106222422885ef025e0a9a0d4c1b711fd05760dd887e829f05740f1814f001606140d481e70a3a221c22e81bd1b1621fa0f1c00b030a06ec43f81a9029e002c0c2851d10fa2244443907d0f2e34fc193888883533d840aec00b0a6244a48c081e2829f002c0c2814f230221e20a7c00b02ba06140a781e3112e226c281851908ba07ac7b081a883d7002c35981e38016396c05e818510fa06140ae88870ffa22243f78731114106f6764889083533b2444e414f8376014444a40838ac2020c083411b9d521a02073c5191d91018630c8fea8017002c77a801a803b186430f86810a2a254a005c00b01ce246c03088f1003a435c28e845d0a06053a073c0e700c2002c478851d003a435c22e850302363b244ac40e780c2002c478851d003a435c22e850301ce246c0a7c5350eb634fc193895081cf002c49682770035002e00e806121ae06f400580e7029e23ac15387130e6e0ab447b414f80c2007486b81bd11ee146c08d833111fd046e030801d003608d41b190d708ba14c40448e3d040610c4236820f0b5e39b43f040e7837a23ec00d88ed029e0e8a005c01d00c2435c28c845d037a140c00d88f701ce046c1a683231d9223ac29a88ff00161d9c47786ad052d039e28c845d037a))) (q (q (ReplayFast.packedGroup 6 0xc8c1a9cfc322550c8e14282fd03310a462e9817506a60c1c18282ad073e0c8c04f869d1bfa193404f8a3b033a25641bf828b030e37e472d91811f6e056c70582911b42171c0428b06873f05d46bf4323860e0c8a1a4c09f0d3907a61af8349150a07a4055839b866e40221cbc3511e310e26283840286f70fc428383ab0886100a1b7c46b0621000e001907e813f000c04f402f800600ba1b2c00313f50d7600190ae86a7000c704434d80063e82015c00300550cbe00188a2864f000c4c14323800621a2178c00314210b9e001897e859f000c50a42c9800623f2161c00311a50afe00188c2856f000c4fe42ad800627ca153c00311c90a76001888e8527000c4734291800626aa147c00312250a16001895684eb000c4b1424b80061fe2111c00312d9082e001897a8413000c4234205800628920f0c00312e9070e0018a0a836f000c47041a9800627e20afd0c10ed102d605a908902be13a40e18257043606da0afc0b5221a08d4686815f0351071642e824a82bf427c84488c703fe11b4238837b01fa08940ef8d67115a057c29b853b0902125c24984a0835302d4844820b06b6427c0ff81a903c207141028e8f1ace08243f041c5838a034421841c5866e071452140d381a6352a104c2190525071684d84308353000c05a908904160d6c1a582351a1a427c0ff82570446390c2bc8313005e06a4068823908620714102c459089a259a0e2c205036a07144764205925a071630e81c48353000c0ff8223062600bc11282050bca08246fc8f8300da071c521823b035206fc4ac877f129d06a60d4884084971ac45c8423b849620f411d883e8497092c4ad844f12cd092e22d844912b9057e09c815f09a1082606c808a81cf058468a40b5a13e024484488c703fe02d41ad824b047e08841898209019e03ec055856101a20cdc13a816701cd09d619d82750d3a1a0c3438623022a44e213ad12904b7149c7fd85408413427c84480b506b60d7c12581ff047e0894110820906260bcc2d38003005e096c0df884884b717941a582750c3a096c001802f0b8a06fc41f4275906e3b84498425b86963ab433442098b4e17944ac894f107624b428585c508c2082438b423f812203e483a423b88b6110c420423992b206d447f40b5a112427c0ff8235016a033c4fa40b5812202d48428dbd20ea1f940ef8e430ae20892105c235212a346a101c8a50a59078e254863b08f20c9c76241cf8c963fa20e2c5ad195d070e2b88e4283833acc77641bd87063a420d2c1dd06be34343fd8e628333000c4a4415180063bd45d18df902a2396c0c2835f03ba038c13a869d033219c480b8dc4833308e42978e5b06be077418c8d171e5a0adc7da8dbd1b02096c04b86751d29065e28f847b078612a20c4c003124d06168aa8ba28037051c36186f9003504be87d8430822f274c759899c8107000c041897f0106014c120812f030a3bfc34a844108d6132c02a893712d6258408b8978830b24dc4c08cff11f5020e00180530106027c0ac818482bb000c0ae4185829e000c04f815d930633fc47e414f800624e2041c0530482020c097ced31d6637e411f814b025e16841b2412f9cb60e140ce83492162082a041c05301060c0c265812f08d63bfc0a788f30ca6044c005414f86d642943d9897d0e1e1aa40ae412f80a6020c265812f11ea23e428385c911e60b9c859877d0e7d04be029808309960c0c1b587b30e161c4438786f90efa1aa4673812f0d2a053c30f84e71fce18ec0b8893e829f25a42ac895e825f014c041836b0f661c3c35490a502ba429409740838a4e132c49a808308d63bfc497893b0b5a171c30d902b07321e743cf892b0d521df41bf88bc8107132c49a89310a0e172449790b3075611643bc87291e2224ca029c003010625fc04180531302014c0a7808303123acc769899f030906264c088fb06d606161818d111a01020e00180530106260c041814f00a606147698eb3137a0c0c1a6894b125237e43228287150204fc7ca82ce830b020c0a78053122a23fc265897d065e05743c886ad054e0dec494415d8c3e0c0c7f389648107053c029808302b2000c47e800312c6000c30e830307123f9c4a487910d5a0a9c0c489268107053c30e830300a606147698eb309960594041846b02b9020e6fc814b1556396c0418da082cb243c1cc890482bb05941b4815c830b132c0c2865311d223e43d183990d5a23bc153837b11d50616218861d060616b41c4865f0f0e1e4466b86ad1db20a7415381891245002e005879c82cb247448f85ad1d5a45fa0aec2a714ca1c442e2877d12ce1d0c4ad4159a30212320a7c053127624dc00189391206053c4768ed312560e642658934829f0d4426589350c36142475f80750f3a0fbc39e814f08d624cc1f88930829f11ec24583a9029e24c41d5892e829f143c22b412f800625f4265898280a7014c001809f0996046e0018363013e3eac1b185110d2a19fc33e85cf1f0204f470583a080a7240c001809f00a6046a094c0030b42027a08bc61f075616b408b411b8006027c2658003013e3bfc34a80550882243c484861f0b5a045c1d5890a822f44c45098c8a8227044c4c7861b1325044e30e89a281cf0e0c7f8864f05e103160018c468187000c13a40bf80060e6a03ac521032e19840d24051878632a200dd0b520de) (ReplayFast.packedGroup 6 0x23d21d8c8f7036a25421c8c07d08610e265d4817716d50dee00b83f8864b19143a34321898a0f0216bc37f1d11074e16b87e103a61572188c3b10da10c0e54e8aa107c22a8a17dc1b5129d0bc62a8832485af1f8416b83e307aa2baa16bcadf07ba31c2147ca6b1c060e82135c347082d07f62768e3a83db020c4f8409b846e029404d83f71ee5079e21682f083c703f472d41c1813e0c9a0cdcc431ade30ea0cbc1e107860b9a0b2c52f070a46047e18fb902530ae47ed901480fb09d40a5894d025201f44428275038233e40cb807d00aa0da472d80bd22aa078c2f7819b141205944d68a0f1501066e1b4895f0a12079c30d819b140d079e1cc893e83c7281450e8a1b073228620e0c07d04ea132c442419780fa09d4769888480fb257413a81751bf20e140a5830700fa1a547a38dfd05c2303a03ec27500fa0c1c02a85ef1bf2056c7c1817506d2396c05e8529070a403467c89651b3a3e14385895b0dd611ac268826b1bb60c4411680510b7e1dcc532892e80fb24fc1c282751d6614a40ce807d19f209d402a8e5b017a2a043868cd70e161be4375836912ca257475f85ef12be09ac19684c51b0e25820b2c2751d663ee40a588d722aa0ba4041414ba2361c8c1e2411781f603f4025821b0a7e0e5202ac00b0d32045c00584c51d6645a402a41179d66248c0a5800b1d66446c391892480ab361471586d88017045c0058eb30a52396c6fc806d027e01540b289c51386271c28689bf0b5a11341e181970a3e02f40ce89c107e210dc399874503c612ba0cbc5291bf2396c1c2819d08d6065a02ac1171bf201b472d8385001601547598529033a00bc45988b1115e11ac45585ad089a0f0c0cbcc95100e378c3b485af0ae2108c6ba8b9b21190596759891d022e065c18385290a1a37e40368e5b070a3acc0ce81650d2237f477685411d16166c3288f9301fa0b742478d9282cb3acc08b8925022e16b418385291bf201b41c2853f02ca11341e18c53192a201c6f1821f2201065e0058eb31245045e0058eb3098a248a005c14b032e045c1c280551d6614a40ce8f8300fa070445b88a711560bf442c861b001507067c181171d66070448e89190b5a0bec82541c1833a14a475983851f0601f449441979d6624920b2ceb31241052e251848900aa1342095c1971ef604aa08bceb3123501f628886950c710156759805500fa132c4e5407d80aa3acc09489d11d6607b434c807d00aa3b4c4df8399136901f602a91551d66273202acdf90296396c064807d22aa2aac02a8165022e11ac3e38106822f3acc0d181170786275a0b2c0551bf204fc72d80bd22aa3acc0d181651b76132c05d811713ae27542f2844d0a3e079c0cb416580aa3acc6fc812922aa01b476986990996059422689c3136e276c4ee839913b105967698eb302ca271c4eb89b908d60bf40c68c5282cb3b4c7598929124624641cc891a80ab04a4759805502ca132c4f0416580aa11641fd8df91d6604a48aa806d1da614a42e281ed02ca070426589df078627620e0c53f192d05961c28e611c163b146668f910bb5015675991551cb602f46fc813f08b204a402a85c507563b4c0f6869902ca271c4e1861b08f60fc41c441658b8a141c8bf879f0e5a3c444db839913b501564f2871f13b9014e78d83210f09014602888e9051e014c34c838500aa0bcc1c8835912060144474828f060a0be443d8ed312090156029805503fa20ca02ac90900a223a4147805314ce02f42aa89150db218ec6c285e50d320e142d684670cba1e143c38d3f19ae3d2c481871719de2432029c90700aa21ec02981bf1065014e02888e9051e24344838eb31202015443d830702ca014c6ce87110efa1d0c484416580a223a41c2828f121a3acc480852919be241c0ce80bb1bfa36ec0e0859b1d16382c48588c70a8e3e1448a85111e8e19e424b863680ab01444748385051e14a48068ed3120a3de417e8165122a1a5477f84cb01763f6c15c805519fa364c484416580a223a41c2828f1ef2244476984cb02c9014e14786990d2a43344834051921201441478695122a1a644838527076621ec2d684cb121e216430d85090f2e1e743cf87350e7a1aa43be86590cbe18ec179830305fa240c4828ebd06fe24443498e730a4211ec2f2813f091618141ea84a880a301441d9887b09920a3a028c051120e0ecc43d828f12220f4c41980530a4e132c659890f121611ec283837b122a21640b285c50f3a1e7c3d087950e7a1df42f282d70c050dee14785271966242c28883610cfe19f448685bf0c320dec48443d380a206e44834051876621ec1478555122a1994147890d12121b647b2890309961324535861d0bc6014448843b3851e06d44838d850bca24242d681fd1066119c1d9878d0efa40121d9c28f0aaa245436c863b0d32196430e8a27120507f6484828f0aaa24546c285e50d32149c659890b0a1617140fe877919ae289c38b8902875f1a5c06143a98a8a40ea1d3cbbb18ba05ec5c040cf8f7228ac7d140779216171c4b7403f874e00fc19d819d1d82280201fc3a7033e0cec0ce88ad019e01dc0009081007e1f1c81386d1005d01c60008071068e0cec02685bf04aa3b2a1d3c33b1eb50e96756866687472d940c08aca873f03c459140f5952603d457b41c3838606dc17b81a885230a4414e432393de)) (q (ReplayFast.packedGroup 6 0xd0e886821d010a01fc12988131332035424b84d0867304e487a826b1a1905960b2807c866f005c00880e0864b02ac6b481268647116403e430d89021282113c07d044e1e6c7a84067813e019a181c28b0a22019a0e9d0fb00f906ee1e1807c82cb05943cc8ad107ba31220c2cd0b1a25054e0e9807c80cf082403383af1afd019e1b08303030a0c341be8dab1efe054c04a80670376036a0c2c323030a0c0c0c488631e5a18b42664323830a0c5c1048199018628341918645064a1a0c1918319181217bc0f043258632303218bc3af04110c0e82c912a830b08240c2915514ea44aa0c2c31703090c061d5807c85e712bc26f84ac8257171c09542eb9eea4232172c48f1ae90b7e156802e84eb37dc30e8788844f0c0c1138b6f07ce2dc2113c3e507c62e02067c7b902fe033a001c29d0006053a0d1c5bb101d01f62188275034625942948ded129a01f4769893f05fa089c1c28fdb181d089e13a81a30d2a259203ec2750346259403e8ded1485068e16f894d04ea068c49783591d81068e16f894d04ea068c479911b027e0b944b086d90c76089c442830512ba147c3a3422784ea0d540d188f305ca258476984cb127e257c75f8eaf044d068e0d1843080a70bfc30d80530cb50b96218827505be1eac4a642df870e0e4416f843122aa290a16fc2df12c105be293835f070a09c46fc81fd1ea605bc7e58f7c85bf0e1c1c88a4304ea10c42948ce5127e0e6478942ad8a1e11ac717428186ee14a40ce850f0d32413431c427d836a20c213dc4c5077909064f780cd225108061c18f3283d309042e3906483b32834061413186a627ba04dc35f03b20e0c3e0823502623f2c456827b013608040f4426d8a16233c384917e83d309b40f442719bf2019472d4213842e09fa0ddc34304e103460688213037608f60618208842703447e189ee83fb0df46d581ad02b6386a0efc1851afd06466bd83ce82f31a640244117810a3a32065c22b1bfe0882024c39506360dd41c983371d660a941408f010092032c287846b19663cdc0fe84f102da108408c87c681970dd41c98339072a032c08b821301fa09ea08bc37507260ce41528f01019605e4775804906760e54759811702da37bc0b48017017204040c88215047a070208bc37501960a041c98339066e0e5429d853703be085408b827d04f622b44638f0318de13420efc37507260ce4780817900923acc0c841799ab6357208bc04906ea0a041c98339072a085408b827a819700bc024837507260a94780828106720e547758eb302f2032c0ef8107017237bc1568d6308623d440bb818115510ab60838179019602e40208eb3217a35440e9843083bf0dd41ca839306720a940bc8281066e3acc04288ad03be13140b68f0283bf0dd41c98337072a13447ae8de90db105e613d8213020901261ba8393054a3c0414083371d6601240bc88db0a1e11ac659801f1e6e13c4872417980920a941df83bd0a92151426286510db10126152837505020e4c19d83951dd63fcc7598007010a37bc0218107020211ac01785e10a7614dc02484c5091e1d3427e88c7047a08540bc4049854a0dd40428043020e0a047598def08d600bc7758ff30bc204047a580491af242f424c8d5102f305e421881df07be05f40c08b5085030dd47a581390a1a0e4c19d8339072a1f242938e2f19660ab4463827b0502084c2608100859f18741f442c382fa2a92156c49302710a9618790811e820e5214dcc330bf230d2145c511013d080e2c68e3883ef06040be8b5883eb2a9c0bb8ab683cf300c0c18b6283bf2c1c2fb8b08838b401c69b41c18a7612d20cbc5e3027207120b2cc4b18a60f6456a415983ea0662066c1c1019a0f4c0288e5b03c202f42f78cf1089a01f2095c369045e07dc82e40cd819a058404f812b02b200ba095c1c123020334095817502ca0d340b082911f5a0d4478c85c5044505960958385019a46040e08161013e06747e1802f02ca0d7c1458c8482cb0d447d681890446053c1b485c506023c62095c161050903360b0809f147614bc1c2812b02c2460472d80cd019207040b282c3013e28dc0ce85b90b7616d40f49077055a007c2968d09059e144c0f3412b825602bc0f08e5b019201f4635844d070a307410181968257396c0b0809f033a03f403e8c6b0a5e28ec095820b0536164c20890fa825707048c08df9027e0e1403e8441031207842f78e5b019202f41a885090256336c17385bf03be14b40cc82df19e6053a14dd1810a5e144c057819d1c1617d42dc829b091e109a0efc16502c2027c34e8d9509a505861bb809f0a5e46046fc8e5b02c23ee417283fd21020c3c3498cd306b638845418633038201442e38c41180e195461f416183be0ddc66983d31cb603246fc809f064e053c1aa861d054a01441ab85c7045e18a40b0830f03aa021411042a586ee334c0a781e1013e0c9c6fc813f23020d6c69085d721020bcc17381990a3e0c920efc37719a60f4c72d80c9017a027c19381e1029e088c7d685ef0e2e0a942e2844705d61e7c28f877d05ce17fc41085a703be42f2175c32703c20144175822287a746040c44357a30206240e08e5b017a3ff40f0835706da06621abc5c706ae08bc74c814f0dda335c4d8867282f32f1c581817917190f161d885ef11d606d448d43b3822606d44f842fb85f6) (ReplayFast.packedGroup 6 0xe14806850f033a2e6c048908d061a007c17280b10a7e0a0a069c29d005e396c6fc80c1001a131401580d30a7e37f405d842105c209e417140e7983630941c48ace81a70a74262802b018214bc017840518d6396c6fc800d0a1e067406981530772123c27e83f501ce22e418e836118b9034e297802f053a143c2a084c51cb637e41c2900d200e40cc713826917da00241dc82071b220ca401990888183003414e852f070a00bc23582b5201a03041b080d28183143c53088071a4a378c1b7810d06190036017829d0a1e14bc1c280c1201a00340968a61100e378c1b78769061904b61b080c1053a00bc23580d394a6309a060c19d0a5e00bc14e850f018213f4240847f098a0e1424b8493091e40346fc8e5b18d63adc069853f1bfa02ec21082dd103207bc40a40d39b2205b472b40c1805e0a74287838509ee0fd409980c1076e18bc12684a0818300bc14e84c5026605bc1f985dd07ea36c41c2852f2032101405980c10f76067463580d3146604b47ff841107c62222096c49b1c9604b2099c3f307ea13dc262850f077204cc250862f0c4e36c440c88090ec50306017802b1f0603020b6ca61200e054a060c359050100ae444856702da06dc14e802b223636142f288251bae030443c41b785be0a720b6c29d005e0ab414e802b22361a6420e80508297027c18b402b82960a9c01581b68297052c01782ad0561052e0158888824705b47a98377029614a47be402b80561a64269402b827e0f5c0dd82f302da3a741eb8387005e0fec64e84d308d6235420e8309167e048c1598b2100562dfa179c14b047a299c05e8d850db2179431d829b1ef60bca210c5270a1e06741c28dbb017637f42cd909909fa184425990911c16121c2478fc5084d10766e08f9c882f12cc7c84413866a387a202c3d508070f5c41643f7802637ea1f6cae504062bc2197cc8319360e2457e429381260a4a15fcaef04062bea15bcf911a5109f6114822b00de09f2096c1bd025a1f22150c8f703722542094c3850a5204a2149c40907f1036e0488db71bea036a0ecc1d9041106a62929038805300a41b08bd8805300a45ea8293157206a415b8bd704062f4c71883690f062d6c2658bdd043e2f4415d8183054221fa15bc3f703530a4c55c82b70352022423a42b7865e0a720d4c2931572087c1498ab900522f545eb820317a61e0c5ee8e3116b60da41978bd105760a8415f84c7056e06ec0d4432f85262ae410f817517a2060c5ad832f02fe2e52197c4d5093e2f7432a82c717bd0a4e0148bd507122f4c7188b5b0302100c0148bd507122f4c2028e35080a100c1f68bd700522f541c48bd31cee00bc2098257065e2f6c20b82bf00ce171c149441797ba0fb45eb840508061874149809f08e9101620183ed17ae00a45ea838917a639dc58780f1041210146bc84c705ce06ec0f04405813e104c5ed8257064e171c028440387da2f5c1fbc53f17c10fb601483ab17a9088600283c0805300a45358bde8053387455c8e19172a165c11082151bc62f3c5e980291cd62cc4075878a8443354411043e99aa6338408243e7817e08221f2cb971742098c59541238aa643fc5a6410b979a331c5c98be7021605dc09143e383760d8464a439d873a07821f0c32306c2181a1efc95311f206e442143dd87ba06e446f895887bb210c30d884887b722b468e43d983720b2203ec3e500f90eb61d6807c87af113403e43d588ce01f21e9c3e300f90f0e1f0807c875f0f7c03e43ab87ba01f21ccc3db00f90e261ec807c864b0f5c03e420387aa01f20fbc3e700f9036619280d883eb07dc0fa41a586320692041c3870105034e06986ba823705d408d405780ae080a005c00b01990c0e181881e86d315d452a414b8296033202ac0550199073e29581ce86c73d1c0334357860643e21a1c3670cc50ce60bb8183174d0b4e00885cc8567154c31a42b18f7615540e3429b887a138421c428b824e0cdc09b427d9cfa054a077c0ef168203ac57a40ef81ee03ba135ca0d0f763bcc0e34237805e132c6bc401d9b920072039c07300f9078e6e5829b1b9617ec2fe8c3c82370674067cdbf04fa20ea022c04501120d8c1458357013e14fc33e8537008a03fc235811b093e033a08dc3630516027c1ab846b008a03fc29b853f0cfa19fc2e78343005e443407e811b0922125c262826b07f20da400b805f06c206541c4411b86c60a2c04f835708d6011407f85370a7e19f433f85cf068601f4268811b0b5a00bc0ca81e28237027c1ab846b05160d8c29f867f0b9e14dc06a80450236157c80541e381aa00bc1c48369046e0706042807f003d06560c1817f16a9046e1ab81e30089033e01c833880bf017c80086cb02d50116022811b013e0d5c235828b06c614fc29b867f0cfa16fc2e7804d056213f424b8d9b1b52121c0888195019e00ba022c11b013e0d5c235828b06c6149429f84c9098a19fc33e802f0b7e173c02680d50562070406782b3026e02ac0228253067e0ad208dc09f05160d8c08d8f0e808b011419287488237027c1ab846b05160d8c29f85370cfe16fc2e7804d0562046c27e42b195b60fe404b81008237027c1ab853f05160d8c33f84910c1a046c74382b105a6203426884b3223e16521c8c4971b3636a21b4c0ff10bd0d862d6807c86af3bfc04f43538ac240ba1a6c0970205)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc87f82eb10b600dc6ae88730c3e01aa0a0c5710ae604cc438412d87ae0c8c22085750ae215cc0a08e5d0259050634a8a4c827f04ac2fc8c1907a62b32099c6951cb904c660c8203184504b650f84b9196504ae095820307562b82095cc7307a62bb208fc46b0ead04764aa81b511f5036e5518399153d034e06d80d307a60f0c56b40db98962b5403e8c5c81a72b440fb8c4c81a30c8c17d40c587ae0ec2060c389176501ae0358c9915f60e2464040bf995a02c61e98afe81530f0c03e8af68143380c7678692810738840eb4079960e32941c48c8e80ef2ff45a58cc3194a377c5e5406d97ae410401a8adc80d701ac63a83ab15c501ae1e982be80cf14a41be8c791da606b4268815b06dd01862a383b707f100fe086805e806701442e48076805b00b40c08177156900b61618b56803b09ec6a3401b91f206d44a940159d0a1ffc083400b87122b62001c003003644a401980150016014401681a4802b000c00a809f0066006c164814f0fa20072019c003002a027c34e803300060a1400a809f0332006c16481b5053a0bf45d28c0f028e0c6417384c7018900ce0168015013e000c142832706a2078400d82c90a4604fc0da829d06d602240198101017a069c3628cd71d7e131c105403380060a1400a819903c2006c16481b5053a0bf4005805105ce020c74e8645037609dc174831900d63162016c1e1002a027c193800b00a2000c142809d015e09b4111401b819a0056104800313de44ac00d8003029e077c1738df9027e3f0c0cc80150509006e104800313de002c0a880508017002c0cc8003050a04c4019818923020b2400d8003005a053c0058199026200cc0f28188806700b40a7800b03320c2c016814f00ce033416480030d3a303c14880330dd60e72019c02d029e019c19385c700060a141a786e50f2e360c75f866903aa0184105402d805a000c142809f019a0572016c003001604c40cc401d8532000c1428083003706d414e400b80060a14005832700ce053c14b87110efa1c2c37c8d3f05ea0a1c04f820906ce092c00d825f0706007478f8759059a0b9c31d86430c7e14ac34985e503c20f646f284551cb6170c2e080bd0ed60a6c36d8a76803b000c142800b064e027c10483eb07b1006e160800b00060c9c04f8209050a019c0a782970e161be417a834f031208bc0dc82c9003a3ad452d831d07d63c7c00d8a46803b000c142814f052e1c2c37c82f50582297c18e83eb00060a1478f8a4b00370554173400b80060a1417e85c700060a14332866106ce0d3c1258f6b072e1c2c38684dd0a161bac3738cd70cd2006c00581890bbe08bc6c18265005a1c04133856d011e0a242f485ed0d421adc05f80a08017000c14283671ed61c443be800b0bca0d84300400b84be000c14283671ed61c2c37c901107ce000c00582c905ce051c168401b80060a142e383671ed61c443be801b0bca180c1eb81e0803700cc196822d0496000c142801d03120d9c7b5870b0cca000c14283670d3a02ec53783830592006c17340338496000c14285c706ce3dac388877d0b0e0d3c3868cd70cd21b9c385839709ba136c330824706861c04122802d051215b4019856d0496076c36686a10bce0782019c5870eaa1a84732401d8b8e0d9c7b587110efa161c1a7870d19ae19a4373839709ba136c38586610bbe04ac1178d83005a1c042b6828903b61b3435085e90b65000e03681991c46053c03c829d05ee000c7b0832706aa0a1c00e818906da03341648033015201441ad861d007e08b41198231018215943cb879d0f3e1be437b877d059a2c6415482610c7e047c08e86010b56072a01fc06d0332388c0a78079053a00740c48f61064e000c066803305920d741aa82870cc20db434f86c5007d02a600180cd06ba3d841938e23029e0d540368199050e198400e818906da08bc38387a31bed000e1048e23029e3d84193801d031201b40cc861d00f20a740018a0080f3388c0a78f61064e1874036819905f23bd418d81e900a100fe37781e0803b01b40cc8d8b029e00fc03c801d0f3a1aa417c861d01370d8432f4079807e0d54068403f9ec20c9a00ec0d300a208d47288ef506b63514111809b029e1874693908b0152159401f85bf018201e400e8a01052a266a04dcef506ea026c7cf8fcb140202c44cd40d39bee03466c5814e800703440ec81e11996000c11140d18c8a138c821908e80db052c03682a50311030e1fa875680db0dcc187806d1a420142060c5bf0b8a0964057822280db01b41b980c119a6053a060c22f064e171c164837106ba19cc376839c80db3f0c14e806d060a39c40a7406d80da14bc187819d0182034413940c18d2e0c9c0f0818907fa17bc60486831c42068c54a8d4d029d01b60b0823c806706640a082c8800714bc1c280031f8a01b46c5915500da1f7c14e83850a5e000c8068e5b01b600dc0588df917363e0c0ce814f064e01440ac85c704160e8c2079038800745541209155041237e42978385201a030c0ce87df1ffa000c289903907ea06c46cf8475147e38946a182c700663b12036d15513dd000e2f1800302720d945b3402b80da19ac162400d81820034017829d0a1e14bc1c2900d1bf2034c53088071a4a40641db84c5005604b42118fff084e14fc7138e9309e637f40ff82e11ad904b66fc8e5b0a5e) (ReplayFast.packedGroup 6 0x7a62a0800283cb14f400141e18a76000a0efc51100050766287800283af169c03a83af00fa30420eac3ff008a398201fc0030a7e061c0bf8183159e2e945b480fd007d073e29380028393080400141918006149c0ea4039800600bc2358039020e02b4082850f032214940e480690962391c73680d71ac613f456d81e2839300bc0c88039006a016c0e781c8806b000c292846b020e02b408281530642106c20685450a8e078c528803483ab0e0c0954191800600bc23583e90321072e46e8f22832306440014039800600e46a9819194a600bc2358c1d111a06ec44440398006294c017846b007203e40e4819111120d840e3cb37183a309c21981c68393000c529802f08d6222443e83610bde309c0e3c06d185500e6001802f08d6040c02e8039039213dc1fa81c70eae021400f852d0f7e436a0e3c003005e11ac52981c68393000c23584c50a1e34f4212812d1e45071e00183610a4a071a01cc003098a00e46cb8003005e11ac26281030a4a294c6fc828b06c2071e1c1812b184d07160e281c715fa0f0c58041c780fa0f4c65841c599122b940fb8c8283870e641d78afc837b04b40a9410f9172043a0dbc7c9000506c62ce81a79aba018c0f541a582ee2e0a0d1cb0719720eac6524199885604c20c4cdfb025b0214096418584062aba0b7c313004e05720b6c4c9000505760a883450b5d05460138d2882830c140a0412d8086041a041c12b004e0e0c69480830d1504ae013901882530e141b1410f98ce31441928c5a81cb30941928c1a8017316c0058c5081bf186c428409f8256039203acac3158a0c94564405780ae01b62c9805b804e16ba02cc53f0005015e1b0804f800614fc6604035883216f2014c029006a327c1018cac806b0f0c1928c968053321c639839918f9009e03a80290aea009c6a882170199009e087857700ea00a45eb80270aea15c42b98545009e317c63e8cb717ea00d473a86cd01be01641e78dd915ee2d0c70680570d06310202cc02700ea00a42b8804f18be15cc65b857717ae15d463e80351cea1b3406f805a809f043c014802700ea15cc0278683180630b432a8c2e809f15dc03a802917ae009c2ba85730a8a158c04f83cf1bb23864036804f00b2015c59d8b450fe22cb202ccbf117ee29ac094405780ae2be46308e0d14d632ea027c6db0d9e076c37083d1009e318c5f88c6116762e9c2d8826300b229ac632404f853e2bec0278b46813f15dc03a8bd7004e15d42b9812d0db61b3c04f8c12825b009c03a805b98062fac60e805b0eda379c6d98b9d058230bc25f8f90825319545fc410f80ea00a461840cd82ba304a04fc035180639d4616402982a2043c10b80290412027c01385770aea15c42b9852702de02cc0948e5b034a13246ca8185181d027e0a880290a7e0822014c029013e028e34c8002813f00a429f83488053043c07f80fd013e05442bb85750ac6306c0148b1b1672100412180a2813f15cc2b885750aee009c0a8810f042e15141e7809f0a7e310a04fc209013e0224066869d052231a2066c46d01fe3f5c3f6808901fa03341ca812d09aa3ffc1bc84d30f860e3c7bb901f082606243f58b11038617bc61e410f800606646a88575021d05860b68b0a82a315d40a881a302c2069c0d88d5101cd06c655f80eb1665069e0b08151034d068e07184750a7e05440d181a7842e2fba0d1c5750a8a3764073415181c611d429f815082db32441c48ca882a3038c23a85710ae607cc01385770aea43c40b781a3034e04a623a84710a1e397402e81511c4e04a481982bb02d9069e05980e302de396c0d284c91b7d06960138f910f2a3884836818b0aa61af20d1c1f30333009c2a28d6c82df009c1ca416d838a0a0a0b0c0e31ccd05466db8d61084d049636986bf024903960a88c7c804f085410f80750aee15d42b885730ac600a40728c13185a2fac563815d1c322e746148c13039229ac61786090b1e009c0e885c10a8503962ba85710ae6151407291131aba29ac25b81611c4205b429f8475013e10a20b6c5730ae215d407285451aba05847108a6b0b2a444a0b0d113096e12c45358e6b042a0584209846d02da0e0c347869d06360c5426a82d322d5039610f857501ca043e29f80e681cb15dc0148215043e15d42b885730a92158c23a846d01ce027c06683fb0fda1a7418d8315061e0e2c1c684d309aa14ac23e848922d6043c169816f08120a3412f8199006a03920cccc171626090c3f540e580520ed438c871d01be1a940728b15071229dc55d416f8a2615d42b89039084e02b4520416d813e2a6c23b41618a7e29ac0de415d958e0e2460e41598a8a39b20aad0a71ab9054664b838915ed053e2e2823882972ef40be8af6828318743da40b3874206f471040758aee01d42a285710aea02cc0a087ed088201442e38c17040639b461041478bf204c20a0c3d70646259a096d0f719a501d61eb832307aa21bc1ea820901660f5c22085750ae215cc2a284b91aea108c72b83ef09f604b4432835100ea10140a081b5109d05061388e5b18d637e48038b9b00d6423430d887280eb082433284cb0992385443981c70c3601d403582b9109d04b61ea84410ad60822059c3d707aa02cc104809f040902ce1eb832307aa11042ba85710ae615140968141097235d472b842309f60fd443a8d1706ae)) (q (ReplayFast.packedGroup 6 0x2e0558039001613e40248235096a01d2024c059015600e404e800b01f6032408a810f0cf2012405c8e5b023501563d78054823707ac088c14f05f5012607d81eb072a01243d8812305b205ac1c9835b2209043e27c812e817303fc02c809d027e02e403c40c9817202ac01c807581fe04fc03a81d702fa2e7a05cc059015600e400584f901fe0f341e58d5f0aa20044243849303e902ae005813f01fe0164055855104660292055c16d040e016409f80ff090e00446af80a5984a046c19283af15cd02760f5800903aa029404e80491c16088a052c1eb04ed02760f58009001613e409f80fb01720114128824f01560294750809d035639640b180c904ba36a419e849709260af418e810e813b02e402281eb0b7e002c23c809d088204d4088820700720ec411c82fb04da1984285874f11e104460f581d507960114750824f04a200242df8479090e04442c880ff027e011404e90d3023a07b40b0411d808a07ac2208039076208e400d82fb023a09b43308509145e1d3c4c54135817202ac0f58009001613e407f816d041212d401c90f503e902e60f58009001603ec2f080b909f206bc0d583910cf904be2488792817307ac0ea91051aba03fc09f812e816f06ec612400b89fa01342df84fd009a0cec0f580590cfe002c0558032801713f419d8347034207ac05c825503ba0164005820709fa06840cf801f067619fc09f815b026a34940a1400b89fa0cec1a381a103d602e412a819f003e016433f8341072604fc07f81bd007204dc05b86d10286086c0ee84d102ce22e400541bd86760d0402c839302da07740f685e31515050e27e805901fe07ac01c80b7028628a20adc20722c104fe0f5876f1d0a359c0218e130a8e0814149820b091e13f419d8347027e29020a1cc25075e2b3a09fc2552209046e5818389191503661038209048d034e08e81bb076102c61e180b0803b3cf400e40b7862200ba025cbb704062eba01bc13f0199003e24084d0801316fc02c81e5042a003c00487a5006e075413b804d0dae054c06c803b831613f425a811500bd00de00783cd0012003c35e823b0f4a016406640098146003c02c8009040e062c86a803a8013003c02c80370012075413b86d70379002601b800f00b20024751803b879a050a004c037005e00140078059039a002401d815301a612f40c182268077079410a802f0236001c86a848f04c10026017811b0012033c01d804b000a00246b381530dae12f481683ff05aa0df4124404b809643541048b1705b6089201dce13016e093c0a986d7097a3e348164037800e085401b803b02b609dc35a805b019e39841cd867704de3cec129415b80b2021411d828080bf017c6d0833081930df40ad8616817b304c60a8399182102561f4815280bb30741928c12801f003c10a81e500b2025411d80c900ba02f435a805b1cc219dc0668d670f4a384c6b48656817b02f40a9802f040e435202ec0c9012a017411d805905030d84613423f993632c41928c8280bb017435a805b043a398411f86771ad23e1a0a1c14302a5032602c800f012a08ec10a81ab019200bc0b68a0d039a028c0f7c3e304d1073602c81438512016a064c175012a08540d580a3019d02f60a98e7921aa1e94368848f000e098204ac00f042a079402c827b04ee054c06c80bd18de08240b68fe3017a05b40178209042a016413d80950356028c00d80d105f60c045b781771759025605e81e5042a016406c8c6f04ee003c13d8153038209dc007805904f6054c07c80bd02da00bc1048f8903ca085406c8c6f0b7e013427e81d5000e03241ed80951c16050c0f785e11fea0d6c6d18a0307160a04141828716e20e645b64143805e006c06882fb078a0c0463f40bd80b2036413b800f04f6054c2df804d042a02f40c781cc81b32b6c1a68f70817b016405e82310bc102f66fc8045028609dc007805904f6054c10a81e5051a022401784d105020a2c10c8103073602f478180d906960e3411c83b105f604746a283f10a3e06ec6ab40d981b20d4a146c277001e016413d815301460344044802e851716fc0268adb1c2e15820a1c277001e016413d807f02a504ce0a183e507ae2482007c0590266016400783cb051308c4730400f83ca0854144820902da00bc145800f00c63dc473d90550da10a2e0b68d5d1cc207bc0674289833a36340d6806919c20e0471f8e7a850f0c8c1e3416383aa37641e58d5d02c63632142c835037e246a141c2030786065462a4281874e0ce45bb832516dd09ee09687a484ef075402d42739a5e356408240cf819e3e72138c0f1104909a6150884084cf028c1ca42658b2e016a131c1d903423462130cf7109f9037e1ee80df07bd04ce0ea8e6c800704cc001401d803a000a033c067000502ce0598002823f047c00141a98352000a091c1230005097e2108002846f08dc001405f80be000a12dcd3d000509661568002849b09ec001417982f2000a024c0490005092e1478002848f096c00142459d9a000a121c3a10005090636c8002847b32cc0014235a246000a0b8c171000508ce70a800284633bfc001422f9c5e000a116cdf3000506be0d780028447361400142178a4a000a10ac5390005082e29b80028413131400142078996000a102c50d0005080634a800283e714a400141ef8d36000a0f5c46b0005) (ReplayFast.packedGroup 6 0x6ec002809f004638c45c18207030220b203cc077004a008c0028011013e325c718820716f603dc0c0840280ef008c0028011013e29a402580d8804b008c0028011013e29a4012804b01b20622027c0431c9e37ec1728e10809708540c48107025a123c7088e4e804b0014008809f00462bb457b80251c522c142158840804b009458380050022008c04f8a69042a03d402183f6804b004411d8af680470044002802315da2bdc1cc8afe8047008c0fb83ab193d008e65683af192d00460028007004600940258471002207840038415009e01dc1d78271164d013e0b6826b009e01de1b08c9e809f0ebc0dd8b2701e22102008c1e1041629a40ba8181009e39e424e8407002213f2027cb89075e2dea012c00500f215d4534820b03c200940ba816d040e08dc203805b05e213f2012ce3100b2008c0128007171e03c443b40259cee0164594402380b22c1a008c04721e90016002826500220164583807d009d00461328005015202fa002c00506c2022c03b80991aa22fec5348083079a29ac5e18c410596074436d86df0d9e1b0400884a3042e12c410481491c2239f45c48b2717ca1a9c01185630a8a076c6ae8299027500465358c411aa22fec1e68bc303a21b841e88a69002232b403d8ce1093a2d245c480ed00490266716807786c20994643400586c2001464391131c3201da047c00708e10016543824d000a35742a28209077501de0b68077005d022e1b08ae115fe15d42cb808b03f20efa045c5970aea29a48898d631aa237640028abd152e0f040d48407081a2bdc54980e91c52023c0638b0480f7357c03d83ca810705b410382331abe01ee2a28220802307841058407019213f42588d5f07960044863404b8096321c57083af18e5012e072807d064a2bb2016c02d093a082402580291aa6052c0588076809700b424e82090096444c04f4077975e05f4570404b805a127403a804b175e05fc10f8c4e80eb2ef40bf821f18bd012e1048d2f04062edc0bf821f18ad00b6016804b041201dc03a807b171234bc7298b7b04062dca03dc3c307322dcc00e8b7a80ef01645c7404b841200b40bb807b00ea01dc5e18d2f1ca6012a03dc059179501de1e18399175e00745db4075834a2ef2031c02f02fe061c54c806316a201dc03a4063805e05fc031807596a601645ac4063805e05fc0c38a99003a01d41e18e1d03290076031803d003901de1cc8203032a394c5a7407582fe2d3a030cb5f04062d8202fc0db154100c661c803100be08fc1e1839918ed017e0188c3900b2324c1928caa8063018461c80750062017c01e8f23188217f464d405f80ea30e41cc8c2e806330e403a849d00ee082424480610f0600f40ba8177030601ec1cc8ca71772316435e821900be00c45f1407b8f0600f46328cbd1782086435e8bd700be00c6151803107920424092407796fa0e645c3407580c21e0c01e800700b21af403a8175007a001c04580111fc62e4c0bb8bcc80eb01641058489093a2a3408585831e09018661c806103862bc40fb8c9a80c301646558059075e2c3202bc21501b10156197804d87da0f4c1d58c768093001c01fc05d184d00861d783991541002e0cf84811c21001e024800b000e08241074007800e03f4024800b03d600fc729803d00420efc2a4854500b208240878e210166194402680c91a3a067c0e0404d83d600f41df80fd0092018404c8a30807f016400380fd007e015c03d810f00b6166402a8049021e001c10f807500fe021402d854f0416081c026820901fa08140f5807702d60dec01d407780b616642a2815d00ed01ee01f804d0092082400380fd040a07ac103807b03e639641be81ab162e3d4c7b8803a80f7015c6128049040e00e4104822301a5015e01f8049041207ac02b81d500f616d470585490166194404180b50bc1020e024800701fa1a1440e403f810601b401f40838b7e03fc61d403f8106001c10f8049041201241038039007e303a003c00b0202001c04e805901cd01e602c8078813b012400581eb0156083c2c2854f11760272003c0b9000e15d42bd80ba800f02e40058101009207ac1df8007000a000406488bb1ee2153c02c805b021f020c62140c9840a082c6d340b980da0324005810103d602e413c82251ace074a05cc0c9001604040f58e2103a6359c1df911f000a02e409340e5993e0e2457f404981ca01b402481eb03aa016c072404980b2310c08781eb00920eec00580e7188a306c58d8c2501fa100459c843303d6259a087c0e500163874735810081cb016461d81eb00920eec07f800903aa02ac072407b83d6390c022807a81ff02ec02c80c901c902ee05d8059010502ee02c8c42810730ec2fb8c448093151c2a281cf01fe01640598691066a01240ef813c8093002c0e780ff00b21a4419a81eb0166009c19f857d0bc2043c3ca81b70176088c2a38f91082e05b40418039077a0f1408d8048821f15140f58dd9079e055207fc06d00b203ee1b08c3a803708e430d801a8193002c0d840b983e60894115820d1a9d02ae00581a6813b085c1028d6a8107082c0f08007000a0fe4867407581fa084a005c20b03c207ac00582930126153c02c8075079a20141e5823300220014104803901fe04dc0fa407580160164149854f01fe04fc02d80a4809332fc65183251919002e00580590105))) (q (q (ReplayFast.packedGroup 6 0x7403f80a3077e1f1401f854709fa22ec72d4011800215a40018056801700040038014800300a40118007025a000400584f9001e072c27580a70381002e0148007025a098c011800b09a23f840258029000e00043c1840b0016011c12c80230072151c2a28011060601ac00d8361195d002e014840b0096001c0f1802904c600040e0800b0412102c3c1804d0096004c8c08179007d004e0038103005208f4011833700ce1a0c01c8031002625cc32289428027001c1eb8ce88003008c01c8007020e00a4026804b025a008c00080131c22010c87a80208003001c082802314f2013c00040298046085c01484d0809b001c026800702b2011a027c0650da1012e0038189000e012c0968e4e809700a402583410255012e014848f04c6016c0408007009e02ac0368151000e012c081807f1d8a064407040818816075203ec08b00fa05dc5ba8b8507862e2a03ecbc517620f0c5df4077815603ea038c0070205017e01e9032807f017c0358023007200fc0698c1c80d7008c062803880bf008c067403f8046001c067403580be00d40038023019e01ac01a837d00e2396402c8007007d01c6105837d035a016400381ff05c60b740b8406b80be00d40118007019e37e401a8059000e2fb4052405f806a01641ca8315061e008c0f084d1000e0904116805f013a12841698e250149017e305822c807f097c2384035817a00d401f405d8186096a024c199009100060cf80010f8e01c2011c0230402020202ac2010155008e011820702da017402a805f00da05446fd8ec502e5017e011820700ee063404180558046020402c8077031a081c02f815104ca057c02a81650caa01aa02fc0230102016403b807c80bb020402c82150046063403b820702da3f0c1bf812b00ba017a040c023031a01dc10380ab010602ac0408077014902061e680238102016c132802700ee081c05581911bf2080402c90c1010e008c02380cc810f01dc103816d01521eec06e826907ae06ec64c8b3d15d203ac06f4081810e001c6fc8080810f0d8461380231bf2017a041ce7d045501de0c5807680bf02a410383df02da1eec1b08269015a0f5c6a9806f19c2020c1e6805f17762bd45f980ef18f60eb43c5408180b202a40b687bb04d2092c05b4077811237e403b80a902da081c02c821503ca1eec6a980b100b6021c040855101ae02cc6b08da5200502ce044816d1aa601dc02c8df901521eec05885a704d20f5c0e340b1815202b60f783d704d101de044816d1aa637e40b680a90f7601dc1b08ca101570544036824281530c6c133409f92a206fc420409d890611fc268400f890a003a03cd1051bde383c0b44077837609a202fc16d010601e2010c02102ee01dc02f409984062a72031c02f0306018a02fc05f155d01de03b8bb503ee2eca03dc07b175a0304558407b80f60eac1e98baa812b2dbc550838916ed00261ad821d043e3b0c004839481170b3c49a861b1275017e55983991561008602f802116f20eac5c0402180be00840fb8b768087010c1e085491b523a1408280651482073c708407d879a054a03dc185155901e68898ecf038901de1d583af1775015e01980048093012459a4025800e00940664049885e04c2020c00700820122026c20907d1010605e803584060f0c60f4029800e015a011c00702da008c13982070312010401a82b700b60224014804d0caa01ac11890c080bb001c13e4047800e04b41e04041806a001c011816f004e02240ab814d0196041c08280411035008e01a8207000e011c0968f230046081c003812d1e461c5473e818f05760042023c035011205b4003815300de08a201ac207000e00d400a819302da0c6404a8207006a016c0ea8010806b001c0c98107015e05b401a8e13012a001c02d8231075100d60038193020e02b410380351bf6008a01ac193000e05b41f48024805300a410183d315a500a656883ab18910096012820307a62b12012cac307563042011c0050bfa001c0f18ac907a60eac60a8c1f004a380a008c011000e008c0f181051d1e054c73e8025044a08ac01484d0804b001c0124029800e0c4c7af4025820a0054747803480470044003806d00b6165c0c480368023001c0088023004a00a410f815100b6317c6208f81083d00a60038028804b008c0088007004a00a60148e4903c50096011801100b6165c6108203182d008e00383690336001c1b481e3007a0f042a385450f06004472485f5014608c48c080470046009465b404786d230ca011c39918410046003801106d2078c01e83c10a8e15143c18023033630b42fa80a304624604012c9f1022602240da80388047001c008836903c600f41e087830bfa066c0018c370a8e151401184d1007217d40518df50765008e61b8193180a1a0c32a8c388023001c008816d0072008c10f806d00b6165c0a3813903cd008e03f800703c6008c2fe8e4700b9008e00381e300fe008c60a82031c8e307a011c007184d004604484d0800b008c0028011013e01dc6bc81d91bf6010c78581e90022008c002809f00ee35e40ec8dfb0086011c0128a69009601e41d58b1f01e60f5c4204079992e2c8c5c1818101e2210441281bb02da09aa03bc02500460014008809f14d201e41d5807700f60854027839e80f7004400281a280ef01e41028077002200941d5820904d6) (ReplayFast.packedGroup 5 0x6c011801311050006000805e806300047ce402d839e04aa008c3d5002100ae03980108053073c0fe402780020a12012c0010cad008600087ba803f36fc008401d9ba2004200dc1b3002100660dc8010802f06fc008c011002e00647118001002e3d8405180a9032d0066102808f045d005e000883b0002005c4248001002220fc2e2917f19b20f8200bc3610402015461d4015841200d2008c001002e00441c3801b002a001c00c801d10910056000801100360e1c04f8017070a005200ec01106a2006c183861b1d7e1e74354809a80370004011882480330804007ceef0011000e0e78209033a00ac02a80350772003c0e58002802f00040118011070e033a00ac209108a073c1b0812b014206ec1eb803514fe104464a40118022004e05180768023000441d400b85fe002a007c0231c65002e029831f1e35002601184d0800f000442181bf12a5001606e8001800201dc0f2807f010a0014014800707d239b425880d709fa00240e0809700210026003800100ee0014736854f07d201fc72381e51c8a00a400b80d5001202bc25d81c9023d002600380051cda153c004854504621772004c00100fe001472380071ac6078a000c0050002008c0038107020a0244034800907d20f347368d51041212c42a88545044a08a408b801f001604e40f88637008a01f401c400b85560abc08c4009800a001c7358104800b004c02a8001002601b402d801503aa001c002821f006d0016009805b002a07542a78023007200040148007000a0e5436a81e500160214004801b00e222ec27e803b001e00cc00c802d1fc6018a00dc015002600140058009010a0e540f286d5000e016c0ea859900da008c01c80010052038c07c80330b520064046809302fe00ec5978b99177a031c5e4401998be313c1018c568017008c01c8001000e002c08340058026016c00a81d50a9e01b40a88027004600e4014812b1d8a0b5c0888005043a28d400c801300b600540ea8005004600e400380d100f201d200cc01300b600540ea80230072001c02880d104210056009806d02a20004003801503223b1402e4015802a029c009805b0b3201b40a88023007200040148007004a087c07c81c1001e006460181e702fe04345ce401984fe0124030810d09860bb40d5801912e604cc4ca40158026008c01c8001000e00940c1821f180630041018bfe8017002c082401380020102008c0930205002e0b2818702fe060c03d8b9b153e026404a400180160004003827a801700046b385691cf2012c011800b0412004c112822b002201bc763824504ae0c7446c803e8027002c2478209040a00040148077007a)) (q (ReplayFast.packedGroup 3 0xac016801700020d840088af500b22c0a000c385005a00047a2801519fa0bbc76240178412001e003800b82ea007a003c017000e006c4a9800b07ae2542005c05112b240ac3cf877d0b8e180c7ee89590c361424028833305fe24f413a892d20561e7439e87970e6a0cac01081fb02f6340c28f8950800f005c01380210016001c1be8e5906be067467d80250051009e4a9801b12b2186c2848f8300220d840a0893d125a0bfc1af83a50cbe07742df878d202e1df401386050bde2542005c01b12a6256449e8645028a002a003c01b002e001c496842d12b1006e1008019002e23c40ba8129024204e45b440198032) (ReplayFast.packedGroup 2 0x8c0018001005d000e003800b000a000c0044005800e001402c8eee8017008c0038001001a001c0028059001d00160088361000a309a003c0130002008c018400580020064011815100da06447628899000a007444940018026002c1c2800702ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26498 : (runProg 6 (evenMask 217) (s26498,get4 s26498 0) p26498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h64 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s26498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4182 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),(R Z5653 u100 100),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1943,(R (R Z7634 u24 24) u88 88),Z1943,Z1943⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R u84 Z175 84),(R (R Z4909 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1198 u88 88),(R Z6599 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z7745,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5088 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1425,Z6872,Z1425,Z1425⟩,(R u45 Z2330 45),Z3589⟩,⟨⟨(R u16 Z576 16),(R (R Z5181 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1593 93),Z7266,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),Z3831⟩⟩,⟨⟨⟨Z35,(R Z4592 u103 103),Z35,Z35⟩,⟨(R (R u84 Z1036 84) u88 88),Z5809,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1972,(R (R Z7655 u24 24) u88 88),Z1972,Z1972⟩,Z2965⟩,⟨⟨(R Z269 u14 14),Z4957,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1323,Z6756,Z1323,Z1323⟩,⟨Z2187,(R Z7786 u64 64),Z2187,Z2187⟩,Z3318⟩,⟨⟨Z475,(R (R (R Z5107 u14 14) u78 78) u103 103),Z475,Z475⟩,⟨(R u29 Z1469 29),(R Z7008 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2395 45),Z3652⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5290 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7339 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z6186 u24 24) u88 88),Z1095,Z1095⟩,⟨Z2030,(R (R Z7680 u24 24) u88 88),Z2030,Z2030⟩,(R u60 Z3007 60)⟩,⟨⟨Z309,Z4984,Z309,Z309⟩,⟨Z1360,(R (R Z6818 u24 24) u88 88),Z1360,Z1360⟩,⟨Z2235,(R Z7836 u64 64),Z2235,Z2235⟩,Z3427⟩,⟨⟨Z518,(R (R Z5129 u14 14) u78 78),Z518,Z518⟩,⟨(R u93 Z1491 93),Z7146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2485 u80 80),Z3716⟩,⟨⟨(R u16 Z795 16),Z5533,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1762 u100 100),Z7375,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u56 Z2738 56),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4838,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R (R Z6454 u24 24) u88 88),Z1161,Z1161⟩,⟨(R u56 Z2046 56),Z7708,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),(R Z5031 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,Z6843,Z1402,Z1402⟩,(R u45 Z2303 45),Z3505⟩,⟨⟨Z555,(R (R (R Z5151 u14 14) u78 78) u100 100),Z555,Z555⟩,⟨(R u93 Z1533 93),(R (R Z7229 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨(R u84 Z922 84),Z5570,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1830,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1830,Z1830⟩,(R Z2784 u120 120),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z5670 u100 100),Z979,Z979⟩,⟨Z1954,(R (R Z7639 u24 24) u88 88),Z1954,Z1954⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u29 Z1267 29),Z6679,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z7757,Z2136,Z2136⟩,(R u127 Z3246 127)⟩,⟨⟨Z406,(R (R (R Z5092 u14 14) u78 78) u100 100),Z406,Z406⟩,⟨Z1440,(R Z6880 u64 64),Z1440,Z1440⟩,(R u45 Z2335 45),Z3613⟩,⟨⟨(R u108 Z595 108),Z5233,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7278,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2586 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4740,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5962,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1976,(R (R Z7662 u24 24) u88 88),Z1976,Z1976⟩,Z2989⟩,⟨⟨Z283,Z4968,Z283,Z283⟩,⟨Z1330,(R (R Z6767 u24 24) u88 88),Z1330,Z1330⟩,⟨(R Z2211 u44 44),(R Z7795 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3333⟩,⟨⟨Z489,(R (R Z5113 u14 14) u78 78),Z489,Z489⟩,⟨(R u29 Z1474 29),(R Z7030 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2412 109),Z3672⟩,⟨⟨(R Z771 u80 80),Z5441,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z7347,Z1712,Z1712⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4766 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R Z6246 u24 24) u88 88),Z1128,Z1128⟩,⟨Z2034,Z7688,Z2034,Z2034⟩,(R u127 Z3038 127)⟩,⟨⟨Z328,(R Z4994 u103 103),Z328,Z328⟩,⟨Z1370,(R (R Z6823 u24 24) u88 88),Z1370,Z1370⟩,(R u108 Z2275 108),Z3465⟩,⟨⟨Z536,(R (R Z5133 u14 14) u78 78),Z536,Z536⟩,⟨(R (R u93 Z1499 93) u125 125),Z7158,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2508 113),Z3722⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5543 u100 100) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,Z7388,Z1791,Z1791⟩,(R u56 Z2750 56),(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),(R (R Z6474 u24 24) u88 88),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2050 56),(R Z7726 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z3180 u64 64)⟩,⟨⟨Z357,(R (R Z5058 u14 14) u78 78),Z357,Z357⟩,⟨Z1408,Z6848,Z1408,Z1408⟩,(R u109 Z2313 109),Z3531⟩,⟨⟨Z559,(R (R Z5158 u14 14) u78 78),Z559,Z559⟩,⟨(R u29 Z1555 29),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2528 49),Z3765⟩,⟨⟨Z926,(R Z5588 u100 100),Z926,Z926⟩,⟨(R Z1839 u44 44),(R (R Z7567 u24 24) u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u56 Z2791 56),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4338 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),Z5733,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1961,(R (R Z7643 u24 24) u88 88),Z1961,Z1961⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4919 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z6720,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2165 108),(R Z7767 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5096 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1445,(R (R Z6971 u24 24) u88 88),Z1445,Z1445⟩,(R u109 Z2358 109),Z3617⟩,⟨⟨(R u108 Z607 108),Z5241,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1655 u80 80),(R Z7291 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2591 49),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4751 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z5994,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1990,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1990,Z1990⟩,(R Z2993 u124 124)⟩,⟨⟨Z292,Z4972,Z292,Z292⟩,⟨Z1348,Z6771,Z1348,Z1348⟩,⟨(R u108 Z2217 108),Z7806,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3351⟩,⟨⟨Z501,(R (R Z5118 u14 14) u78 78),Z501,Z501⟩,⟨(R u29 Z1481 29),(R (R Z7083 u24 24) u88 88),(R u29 Z1481 29),(R u29 Z1481 29)⟩,Z2435,Z3680⟩,⟨⟨Z776,Z5501,Z776,Z776⟩,⟨Z1735,Z7359,Z1735,Z1735⟩,(R u49 Z2682 49),Z4044⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4782,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z6354 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u56 Z2038 56),(R Z7696 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z334,(R Z5004 u103 103),Z334,Z334⟩,⟨Z1384,Z6829,Z1384,Z1384⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3491⟩,⟨⟨Z543,(R (R (R Z5140 u14 14) u78 78) u103 103),Z543,Z543⟩,⟨(R u29 Z1504 29),Z7179,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3737⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5549 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z7501 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2770,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4874,Z141,Z141⟩,⟨Z1186,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1186,Z1186⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z7735,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3195⟩,⟨⟨(R u16 Z364 16),(R (R Z5062 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1412,Z6854,Z1412,Z1412⟩,(R u109 Z2318 109),Z3542⟩,⟨⟨Z563,(R (R (R Z5165 u14 14) u78 78) u103 103),Z563,Z563⟩,⟨(R u29 Z1567 29),Z7251,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),Z3803⟩,⟨⟨Z934,Z5601,Z934,Z934⟩,⟨(R u45 Z1873 45),Z7580,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z2828 127),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4556 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1029 84),(R (R Z5761 u100 100) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1968,(R (R Z7648 u24 24) u88 88),Z1968,Z1968⟩,Z2946⟩,⟨⟨(R u65 Z239 65),(R Z4929 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z6748,Z1307,Z1307⟩,⟨(R u108 Z2175 108),Z7773,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z455,(R (R Z5103 u14 14) u78 78),Z455,Z455⟩,⟨(R u84 Z1453 84),(R (R Z6976 u24 24) u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2383 45),Z3632⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5260 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7327,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4756 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2000,(R (R Z7676 u24 24) u88 88),Z2000,Z2000⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z298 u78 78),Z4979,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R (R Z6794 u24 24) u88 88),Z1356,Z1356⟩,⟨(R u108 Z2222 108),(R Z7811 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3375⟩,⟨⟨(R Z508 u78 78),(R (R Z5122 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1486 93),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u108 Z2467 108),Z3688⟩,⟨⟨(R u16 Z785 16),Z5526,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,Z7368,Z1756,Z1756⟩,(R u113 Z2719 113),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z6434,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2042 56),Z7703,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z5021 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1392,(R Z6838 u64 64),Z1392,Z1392⟩,(R u45 Z2298 45),Z3498⟩,⟨⟨Z548,(R (R Z5146 u14 14) u78 78),Z548,Z548⟩,⟨(R u93 Z1527 93),(R Z7187 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨(R Z906 u20 20),(R Z5559 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1822,(R (R Z7506 u24 24) u88 88),Z1822,Z1822⟩,Z2780,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4904 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1193,Z6546,Z1193,Z1193⟩,⟨Z2083,(R Z7740 u64 64),Z2083,Z2083⟩,(R Z3205 u125 125)⟩,⟨⟨Z380,(R (R Z5066 u14 14) u78 78),Z380,Z380⟩,⟨(R u60 Z1417 60),Z6859,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨Z567,(R (R Z5172 u14 14) u78 78),Z567,Z567⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7259,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2553 113),Z3827⟩,⟨⟨(R Z959 u20 20),(R Z5627 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1920 u103 103),Z7610,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2843 56),(R (R Z4169 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4183 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),Z5658,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1945,(R (R Z7635 u24 24) u88 88),Z1945,Z1945⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z178,(R (R Z4910 u14 14) u78 78),Z178,Z178⟩,⟨(R Z1199 u88 88),Z6606,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z7746,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5089 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),(R Z6873 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2331 45),Z3591⟩,⟨⟨(R u16 Z577 16),(R (R Z5185 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7267,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2558 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5823 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1973,(R (R Z7656 u24 24) u88 88),Z1973,Z1973⟩,Z2978⟩,⟨⟨Z270,Z4961,Z270,Z270⟩,⟨Z1327,Z6758,Z1327,Z1327⟩,⟨Z2189,Z7787,Z2189,Z2189⟩,Z3325⟩,⟨⟨Z483,(R (R Z5108 u14 14) u78 78),Z483,Z483⟩,⟨(R u29 Z1470 29),Z7011,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2397 45),Z3653⟩,⟨⟨Z724,Z5296,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7341 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4761 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z6202,Z1114,Z1114⟩,⟨Z2031,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2031,Z2031⟩,(R u60 Z3008 60)⟩,⟨⟨Z310,Z4986,Z310,Z310⟩,⟨Z1362,(R (R Z6819 u24 24) u88 88),Z1362,Z1362⟩,⟨Z2241,(R Z7845 u64 64),Z2241,Z2241⟩,Z3460⟩,⟨⟨Z519,(R (R (R Z5130 u14 14) u78 78) u103 103),Z519,Z519⟩,⟨(R u93 Z1493 93),Z7147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2505 49),Z3718⟩,⟨⟨(R u16 Z796 16),(R Z5534 u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1770,Z7383,Z1770,Z1770⟩,(R u56 Z2747 56),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4849 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z6458 u24 24) u88 88),Z1167,Z1167⟩,⟨(R u56 Z2047 56),Z7709,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z353,(R Z5034 u103 103),Z353,Z353⟩,⟨Z1403,Z6845,Z1403,Z1403⟩,(R u45 Z2305 45),Z3506⟩,⟨⟨Z556,(R (R (R Z5152 u14 14) u78 78) u100 100),Z556,Z556⟩,⟨(R u93 Z1535 93),(R (R Z7230 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2522,Z3762⟩,⟨⟨(R u84 Z923 84),Z5572,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1831,Z7537,Z1831,Z1831⟩,(R Z2786 u120 120),(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4332 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5682 u103 103),Z980,Z980⟩,⟨Z1956,(R (R Z7640 u24 24) u88 88),Z1956,Z1956⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z189 u100 100),(R (R Z4914 u14 14) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1281 93),(R Z6706 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2157 u44 44),(R Z7758 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5093 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),(R Z6882 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2337 45),Z3614⟩,⟨⟨(R u108 Z600 108),Z5236,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1639,Z7280,Z1639,Z1639⟩,(R u49 Z2587 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4742,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5966,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1983,(R (R Z7663 u24 24) u88 88),Z1983,Z1983⟩,Z2990⟩,⟨⟨Z285,(R Z4969 u100 100),Z285,Z285⟩,⟨Z1335,Z6768,Z1335,Z1335⟩,⟨(R Z2212 u44 44),(R Z7796 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3335⟩,⟨⟨Z495,(R (R Z5115 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1475 29),(R (R Z7056 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3674⟩,⟨⟨(R Z772 u80 80),Z5459,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1723,Z7353,Z1723,Z1723⟩,(R u60 (R u56 Z2639 56) 60),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4771,Z87,Z87⟩,⟨Z1138,(R (R Z6247 u24 24) u88 88),Z1138,Z1138⟩,⟨Z2035,Z7689,Z2035,Z2035⟩,(R u127 Z3042 127)⟩,⟨⟨Z329,Z4997,Z329,Z329⟩,⟨Z1380,(R (R Z6824 u24 24) u88 88),Z1380,Z1380⟩,(R u108 Z2281 108),Z3472⟩,⟨⟨Z539,(R (R Z5136 u14 14) u78 78),Z539,Z539⟩,⟨Z1500,(R Z7166 u64 64),Z1500,Z1500⟩,(R u113 Z2509 113),Z3724⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5544 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7391 u64 64),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2754,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4859 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R Z6478 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2071,Z7730,Z2071,Z2071⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z358 16),(R (R Z5059 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1409,Z6850,Z1409,Z1409⟩,(R u109 Z2314 109),Z3536⟩,⟨⟨Z560,(R (R Z5159 u14 14) u78 78),Z560,Z560⟩,⟨(R u29 Z1556 29),Z7242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2529 49),Z3767⟩,⟨⟨Z927,Z5593,Z927,Z927⟩,⟨(R Z1840 u44 44),(R (R Z7570 u24 24) u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u56 Z2793 56),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1023 84),Z5736,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1962,(R (R Z7644 u24 24) u88 88),Z1962,Z1962⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),Z4923,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z6726,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2166 108),(R Z7768 u64 64),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5097 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1447 84),(R (R Z6972 u24 24) u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2360 109),Z3618⟩,⟨⟨(R u108 Z611 108),Z5245,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7292 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2602 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4753 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z6006,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1996,(R (R Z7673 u24 24) u88 88),Z1996,Z1996⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z294 u78 78),Z4973,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,Z6773,Z1353,Z1353⟩,⟨(R u108 Z2218 108),(R Z7807 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3357⟩,⟨⟨Z505,(R (R (R Z5119 u14 14) u78 78) u103 103),Z505,Z505⟩,⟨(R u29 Z1483 29),(R Z7106 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u16 Z2450 16),Z3683⟩,⟨⟨(R u16 Z782 16),Z5516,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1736,Z7362,Z1736,Z1736⟩,Z2705,(R (R Z4049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4804,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),Z6370,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2039,Z7697,Z2039,Z2039⟩,(R u60 Z3054 60)⟩,⟨⟨Z340,Z5007,Z340,Z340⟩,⟨Z1385,Z6830,Z1385,Z1385⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3493⟩,⟨⟨Z544,(R (R Z5141 u14 14) u78 78),Z544,Z544⟩,⟨(R u29 Z1505 29),Z7180,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3738⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z7502 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2777,(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R Z4876 u103 103),Z159,Z159⟩,⟨Z1187,(R Z6531 u64 64),Z1187,Z1187⟩,⟨(R (R Z2080 u103 103) u120 120),Z7736,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3196⟩,⟨⟨Z366,(R (R (R Z5063 u14 14) u78 78) u100 100),Z366,Z366⟩,⟨Z1413,(R Z6855 u64 64),Z1413,Z1413⟩,(R u109 Z2319 109),Z3543⟩,⟨⟨Z564,(R (R (R Z5166 u14 14) u78 78) u103 103),Z564,Z564⟩,⟨(R u93 Z1580 93),Z7252,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2550 113),Z3806⟩,⟨⟨Z936,Z5603,Z936,Z936⟩,⟨(R u109 Z1905 109),Z7606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z2831 127),(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4559 u100 100) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1030 84),(R (R Z5762 u100 100) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1969,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1969,Z1969⟩,(R u60 Z2958 60)⟩,⟨⟨Z244,Z4931,Z244,Z244⟩,⟨Z1316,Z6753,Z1316,Z1316⟩,⟨(R u108 Z2176 108),Z7774,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3306⟩,⟨⟨Z459,(R (R Z5104 u14 14) u78 78),Z459,Z459⟩,⟨(R u84 Z1456 84),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2384 45),Z3639⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5269 u100 100) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7332 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4757 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z6078,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2001,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2001,Z2001⟩,Z2999⟩,⟨⟨(R Z299 u78 78),Z4980,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R (R Z6806 u24 24) u88 88),Z1357,Z1357⟩,⟨(R u108 Z2223 108),Z7813,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3376⟩,⟨⟨Z509,(R (R Z5125 u14 14) u78 78),Z509,Z509⟩,⟨(R u93 Z1487 93),Z7120,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u108 Z2472 108),Z3708⟩,⟨⟨(R u16 Z786 16),Z5527,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1759 u100 100),Z7371,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u113 Z2720 113),Z4115⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4830 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R (R Z6449 u24 24) u88 88),Z1146,Z1146⟩,⟨Z2043,(R Z7704 u64 64),Z2043,Z2043⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z349 u103 103),Z5022,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,Z6839,Z1394,Z1394⟩,(R u45 Z2299 45),Z3500⟩,⟨⟨Z550,(R (R (R Z5148 u14 14) u78 78) u100 100),Z550,Z550⟩,⟨(R u93 Z1528 93),(R (R Z7203 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨(R Z907 u20 20),(R Z5560 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,(R (R Z7507 u24 24) u88 88),Z1824,Z1824⟩,(R Z2781 u120 120),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4906 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1195 u88 88),(R Z6567 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),Z7742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3206 u125 125)⟩,⟨⟨Z383,(R (R Z5067 u14 14) u78 78),Z383,Z383⟩,⟨Z1419,Z6860,Z1419,Z1419⟩,(R u109 Z2326 109),Z3575⟩,⟨⟨Z568,(R (R Z5173 u14 14) u78 78),Z568,Z568⟩,⟨(R u93 Z1590 93),Z7260,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2554 113),Z3828⟩,⟨⟨(R Z960 u20 20),Z5633,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1924,Z7618,Z1924,Z1924⟩,(R u56 Z2846 56),(R (R Z4170 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4184 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R (R Z5664 u100 100) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1948,(R (R Z7637 u24 24) u88 88),Z1948,Z1948⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R u84 Z179 84),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1254,(R Z6670 u64 64),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z7747 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5090 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u60 Z1429 60),Z6874,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2332 45),Z3594⟩,⟨⟨Z579,(R Z5227 u103 103),Z579,Z579⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7269,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2575,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4733 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5830 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1974,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1974,Z1974⟩,Z2979⟩,⟨⟨Z276,Z4964,Z276,Z276⟩,⟨Z1328,Z6759,Z1328,Z1328⟩,⟨Z2209,(R Z7790 u64 64),Z2209,Z2209⟩,Z3328⟩,⟨⟨(R Z484 u14 14),(R (R Z5109 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u29 Z1471 29),(R Z7015 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2409 109),Z3654⟩,⟨⟨(R u16 Z729 16),Z5301,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4762 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),Z6210,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2032,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2032,Z2032⟩,(R u60 Z3009 60)⟩,⟨⟨Z320,Z4989,Z320,Z320⟩,⟨Z1368,(R (R Z6820 u24 24) u88 88),Z1368,Z1368⟩,⟨(R u108 Z2269 108),(R Z7847 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3462⟩,⟨⟨Z522,(R (R Z5131 u14 14) u78 78),Z522,Z522⟩,⟨(R u93 Z1494 93),Z7148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R u16 Z797 16),Z5535,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1782,Z7385,Z1782,Z1782⟩,(R u56 Z2748 56),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4851 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),(R (R Z6462 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z7710,Z2048,Z2048⟩,Z3158⟩,⟨⟨Z354,Z5042,Z354,Z354⟩,⟨Z1406,Z6846,Z1406,Z1406⟩,(R u45 Z2306 45),Z3527⟩,⟨⟨Z557,(R (R (R Z5155 u14 14) u78 78) u100 100),Z557,Z557⟩,⟨(R Z1552 u78 78),(R (R Z7233 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨(R u84 Z924 84),Z5575,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,Z7552,Z1834,Z1834⟩,Z2787,(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R Z5711 u100 100),Z988,Z988⟩,⟨Z1957,(R (R Z7641 u24 24) u88 88),Z1957,Z1957⟩,(R u113 Z2927 113)⟩,⟨⟨Z194,(R (R Z4915 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1286 93),(R Z6710 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z7759,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R Z6883 u64 64),Z1442,Z1442⟩,(R u109 Z2356 109),Z3615⟩,⟨⟨(R u108 Z601 108),(R Z5239 u103 103),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1645,(R Z7282 u64 64),Z1645,Z1645⟩,(R u49 Z2588 49),Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4743 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z5982 u24 24) u88 88),Z1042,Z1042⟩,⟨Z1984,(R (R Z7664 u24 24) u88 88),Z1984,Z1984⟩,Z2991⟩,⟨⟨Z286,Z4970,Z286,Z286⟩,⟨Z1342,Z6769,Z1342,Z1342⟩,⟨(R Z2213 u44 44),Z7803,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3339⟩,⟨⟨Z499,(R (R Z5116 u14 14) u78 78),Z499,Z499⟩,⟨(R u29 Z1477 29),Z7060,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2421 109),Z3675⟩,⟨⟨(R Z773 u80 80),(R Z5471 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1727,Z7354,Z1727,Z1727⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4775,Z88,Z88⟩,⟨Z1139,Z6270,Z1139,Z1139⟩,⟨(R u56 Z2036 56),Z7691,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z331,(R Z5002 u100 100),Z331,Z331⟩,⟨Z1381,(R (R Z6825 u24 24) u88 88),Z1381,Z1381⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3488⟩,⟨⟨Z541,(R (R (R Z5138 u14 14) u78 78) u100 100),Z541,Z541⟩,⟨(R u29 Z1501 29),Z7177,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5545 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7397 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2768,(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4860 u100 100) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),(R (R Z6486 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z7731 u64 64),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R Z3182 u64 64)⟩,⟨⟨Z360,(R (R Z5060 u14 14) u78 78),Z360,Z360⟩,⟨Z1410,Z6851,Z1410,Z1410⟩,(R u109 Z2315 109),Z3538⟩,⟨⟨Z561,(R (R Z5160 u14 14) u78 78),Z561,Z561⟩,⟨(R u29 Z1564 29),Z7248,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),Z3773⟩,⟨⟨Z928,Z5596,Z928,Z928⟩,⟨(R Z1843 u44 44),(R (R Z7576 u24 24) u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u56 Z2794 56),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4384 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1024 84),Z5738,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1963,(R (R Z7646 u24 24) u88 88),Z1963,Z1963⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z232 65),Z4924,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z6742,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z7770,Z2170,Z2170⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5100 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1450 84),(R (R Z6973 u24 24) u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2361 109),Z3619⟩,⟨⟨(R Z612 u80 80),(R Z5250 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7308 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2603 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4754 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1998,(R (R Z7674 u24 24) u88 88),Z1998,Z1998⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z295 u78 78),Z4974,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,Z6774,Z1354,Z1354⟩,⟨(R u108 Z2219 108),Z7808,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3359⟩,⟨⟨(R Z506 u78 78),(R (R Z5120 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z7109 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2456 u44 44) u64 64),Z3684⟩,⟨⟨(R u16 Z783 16),(R Z5522 u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1737,Z7364,Z1737,Z1737⟩,(R u113 Z2708 113),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),Z6378,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2040 56),Z7699,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u60 Z3056 60)⟩,⟨⟨Z343,Z5010,Z343,Z343⟩,⟨Z1389,Z6831,Z1389,Z1389⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3495⟩,⟨⟨Z545,(R (R Z5142 u14 14) u78 78),Z545,Z545⟩,⟨(R u29 Z1507 29),Z7182,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2514 113),Z3739⟩,⟨⟨Z883,Z5552,Z883,Z883⟩,⟨Z1819,(R (R Z7503 u24 24) u88 88),Z1819,Z1819⟩,Z2778,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4881 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1190,Z6534,Z1190,Z1190⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7738,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3198⟩,⟨⟨(R u16 Z368 16),(R (R Z5064 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1414,Z6857,Z1414,Z1414⟩,(R u109 Z2321 109),Z3564⟩,⟨⟨Z565,(R (R (R Z5167 u14 14) u78 78) u103 103),Z565,Z565⟩,⟨(R u93 Z1581 93),Z7254,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨Z953,Z5606,Z953,Z953⟩,⟨(R u109 Z1906 109),Z7607,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4560 u100 100) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),(R (R Z5766 u100 100) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1970,(R (R Z7652 u24 24) u88 88),Z1970,Z1970⟩,(R u60 Z2959 60)⟩,⟨⟨Z247,Z4935,Z247,Z247⟩,⟨Z1321,Z6754,Z1321,Z1321⟩,⟨(R u108 Z2177 108),(R Z7775 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z462,(R (R (R Z5105 u14 14) u78 78) u100 100),Z462,Z462⟩,⟨(R Z1462 u124 124),Z6984,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2386 45),Z3641⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5277 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7335 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2002,(R (R Z7678 u24 24) u88 88),Z2002,Z2002⟩,(R u60 Z3002 60)⟩,⟨⟨Z300,Z4982,Z300,Z300⟩,⟨Z1358,Z6813,Z1358,Z1358⟩,⟨(R u108 Z2224 108),Z7815,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3385⟩,⟨⟨(R Z511 u78 78),(R (R Z5127 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1489 93),Z7137,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u108 Z2473 108),Z3710⟩,⟨⟨(R u16 Z787 16),Z5530,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u100 100),Z7372,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2731 u125 125),(R (R Z4121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R Z6450 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2044 56),Z7706,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z350 u103 103),Z5027,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1396,Z6840,Z1396,Z1396⟩,(R u45 Z2301 45),Z3501⟩,⟨⟨Z551,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z551,Z551⟩,⟨(R u93 Z1530 93),(R (R Z7227 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨(R u84 Z920 84),(R Z5564 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1825,(R (R Z7509 u24 24) u88 88),Z1825,Z1825⟩,(R Z2782 u120 120),(R (R (R Z4150 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z172,(R (R Z4907 u14 14) u78 78),Z172,Z172⟩,⟨(R Z1196 u88 88),Z6570,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z7743,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3207 u125 125)⟩,⟨⟨Z386,(R (R Z5068 u14 14) u78 78),Z386,Z386⟩,⟨(R u60 Z1420 60),Z6861,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R u109 Z2328 109) u125 125),Z3578⟩,⟨⟨(R u16 Z570 16),(R (R Z5176 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1591 93),Z7263,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2555 113),Z3829⟩,⟨⟨Z962,Z5638,Z962,Z962⟩,⟨Z1925,(R Z7626 u64 64),Z1925,Z1925⟩,(R u56 Z2852 56),(R (R Z4171 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R Z5666 u100 100),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1951,(R (R Z7638 u24 24) u88 88),Z1951,Z1951⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R u84 Z181 84),(R (R Z4912 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1255 29),(R Z6671 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z7754,Z2133,Z2133⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5091 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u60 Z1432 60),(R Z6877 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2334 45),Z3596⟩,⟨⟨(R u16 Z582 16),Z5229,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1606,Z7270,Z1606,Z1606⟩,(R u49 Z2579 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1039 84),Z5845,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1975,(R (R Z7661 u24 24) u88 88),Z1975,Z1975⟩,Z2982⟩,⟨⟨Z277,Z4967,Z277,Z277⟩,⟨Z1329,(R Z6763 u64 64),Z1329,Z1329⟩,⟨(R Z2210 u44 44),Z7794,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3331⟩,⟨⟨Z488,(R (R Z5110 u14 14) u78 78),Z488,Z488⟩,⟨(R u29 Z1473 29),Z7022,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3656⟩,⟨⟨Z750,Z5434,Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4763 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R (R Z6245 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2033 56),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z323,Z4991,Z323,Z323⟩,⟨Z1369,(R (R Z6821 u24 24) u88 88),Z1369,Z1369⟩,⟨(R u108 Z2272 108),(R Z7852 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3463⟩,⟨⟨Z531,(R (R Z5132 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1496 93),Z7149,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2507 113),Z3721⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z5536,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1783,(R Z7387 u64 64),Z1783,Z1783⟩,(R u56 Z2749 56),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R (R Z6470 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2049 56),(R Z7722 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z355 16),Z5049,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1407,(R Z6847 u64 64),Z1407,Z1407⟩,(R u45 Z2312 45),Z3528⟩,⟨⟨Z558,(R (R (R Z5157 u14 14) u78 78) u103 103),Z558,Z558⟩,⟨(R u29 Z1554 29),(R (R Z7235 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),Z3764⟩,⟨⟨(R u84 Z925 84),Z5587,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1837,(R Z7566 u64 64),Z1837,Z1837⟩,(R u56 Z2790 56),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z5717 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1960,Z1960⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4916 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2164 108),(R Z7762 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5095 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1444 84),(R (R Z6947 u24 24) u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2357 109),Z3616⟩,⟨⟨(R u108 Z606 108),Z5240,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7286 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2590 49),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4749,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5990,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1987,(R (R Z7665 u24 24) u88 88),Z1987,Z1987⟩,Z2992⟩,⟨⟨Z289,(R Z4971 u103 103),Z289,Z289⟩,⟨Z1347,Z6770,Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z7805,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3341⟩,⟨⟨Z500,(R (R (R Z5117 u14 14) u78 78) u100 100),Z500,Z500⟩,⟨(R u29 Z1478 29),Z7063,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3677⟩,⟨⟨(R Z774 u80 80),Z5476,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,Z7357,Z1729,Z1729⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z3992⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4776 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R Z6291 u64 64),Z1140,Z1140⟩,⟨Z2037,Z7692,Z2037,Z2037⟩,(R u127 Z3044 127)⟩,⟨⟨Z332,Z5003,Z332,Z332⟩,⟨Z1383,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1383,Z1383⟩,(R (R u108 Z2291 108) u124 124),Z3489⟩,⟨⟨Z542,(R (R Z5139 u14 14) u78 78),Z542,Z542⟩,⟨(R u29 Z1502 29),Z7178,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5546 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7489 u24 24) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2769,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4868 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R (R (R Z6489 u24 24) u64 64) u88 88),Z1174,Z1174⟩,⟨(R (R Z2078 u100 100) u103 103),Z7733,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3183⟩,⟨⟨(R u16 Z362 16),(R (R Z5061 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1411,Z6853,Z1411,Z1411⟩,(R u109 Z2317 109),Z3540⟩,⟨⟨Z562,(R (R Z5163 u14 14) u78 78),Z562,Z562⟩,⟨(R u29 Z1565 29),Z7249,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),Z3774⟩,⟨⟨Z929,(R Z5598 u100 100),Z929,Z929⟩,⟨Z1871,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1871,Z1871⟩,(R u56 Z2797 56),(R (R Z4163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4507,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1025 84),(R (R Z5753 u100 100) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1967,(R (R Z7647 u24 24) u88 88),Z1967,Z1967⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z233 65),Z4928,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z6743,Z1304,Z1304⟩,⟨(R u108 Z2174 108),Z7771,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5102 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1451,(R (R Z6974 u24 24) u88 88),Z1451,Z1451⟩,(R u109 Z2363 109),Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5256,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7320 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2604 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4755 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1999,(R (R Z7675 u24 24) u88 88),Z1999,Z1999⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z297 u78 78),Z4977,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R Z6778 u64 64),Z1355,Z1355⟩,⟨(R u108 Z2220 108),Z7809,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3372⟩,⟨⟨(R Z507 u78 78),(R (R Z5121 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1485 93),(R (R Z7110 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u108 Z2466 108),Z3686⟩,⟨⟨(R u16 Z784 16),(R Z5524 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,Z7365,Z1755,Z1755⟩,(R u113 Z2713 113),(R (R Z4051 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R (R Z6402 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,Z7700,Z2041,Z2041⟩,(R u60 Z3061 60)⟩,⟨⟨Z347,(R Z5019 u100 100),Z347,Z347⟩,⟨Z1390,Z6833,Z1390,Z1390⟩,(R u45 Z2297 45),Z3496⟩,⟨⟨Z546,(R (R Z5143 u14 14) u78 78),Z546,Z546⟩,⟨(R u29 Z1509 29),Z7183,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),Z3741⟩,⟨⟨(R Z904 u20 20),Z5553,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1821,(R (R Z7504 u24 24) u88 88),Z1821,Z1821⟩,Z2779,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4887,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1192,Z6538,Z1192,Z1192⟩,⟨(R (R Z2082 u100 100) u120 120),Z7739,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3199⟩,⟨⟨(R u16 Z371 16),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1416,Z6858,Z1416,Z1416⟩,(R u109 Z2322 109),Z3566⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1582 93),Z7257,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2552 113),Z3826⟩,⟨⟨Z954,Z5623,Z954,Z954⟩,⟨(R u109 Z1917 109),Z7609,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2841 56),(R (R Z4168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4584 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1035 84),(R Z5794 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1971,(R (R Z7654 u24 24) u88 88),Z1971,Z1971⟩,(R u60 Z2962 60)⟩,⟨⟨Z263,Z4955,Z263,Z263⟩,⟨Z1322,Z6755,Z1322,Z1322⟩,⟨(R u108 Z2178 108),Z7782,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3317⟩,⟨⟨Z473,(R (R Z5106 u14 14) u78 78),Z473,Z473⟩,⟨(R u29 Z1468 29),Z7004,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2393 45),Z3649⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5286 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7337 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4759 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,Z6170,Z1091,Z1091⟩,⟨Z2003,(R (R Z7679 u24 24) u88 88),Z2003,Z2003⟩,(R u60 Z3003 60)⟩,⟨⟨Z308,(R Z4983 u103 103),Z308,Z308⟩,⟨Z1359,(R Z6817 u64 64),Z1359,Z1359⟩,⟨(R u108 Z2225 108),Z7833,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3417⟩,⟨⟨Z512,(R (R (R Z5128 u14 14) u78 78) u100 100),Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z7144 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u108 Z2478 108),Z3712⟩,⟨⟨(R u16 Z794 16),(R Z5532 u100 100),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1761 u100 100),Z7374,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2734,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4836,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z6451 u24 24) u88 88),Z1148,Z1148⟩,⟨Z2045,Z7707,Z2045,Z2045⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z351 u103 103),(R Z5030 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1400,Z6842,Z1400,Z1400⟩,(R u45 Z2302 45),Z3503⟩,⟨⟨Z554,(R (R (R Z5150 u14 14) u78 78) u100 100),Z554,Z554⟩,⟨(R u93 Z1531 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨(R u84 Z921 84),Z5566,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,(R (R Z7510 u24 24) u88 88),Z1828,Z1828⟩,(R Z2783 u120 120),(R (R (R Z4151 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4908 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1197 u88 88),Z6578,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z7744,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3208 u125 125)⟩,⟨⟨Z392,(R (R Z5071 u14 14) u78 78),Z392,Z392⟩,⟨(R u60 Z1423 60),Z6869,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2329,Z3579⟩,⟨⟨(R u16 Z571 16),(R (R Z5178 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7264 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2556 113),Z3830⟩,⟨⟨(R u84 Z967 84),Z5645,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1937,(R (R Z7633 u24 24) u88 88),Z1937,Z1937⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4172 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26498 ok26498)
