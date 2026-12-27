import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 8560172037099036901396) (lf 57349)) (node (lf 59926403964965) (lf 12885426192) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 9150548926545760272430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 882790749182656534) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11342520455) (lf 107213658325008) (lf 891802890870915108) (lf 11342520455)) (node (lf 1482805) (lf 9150368773764572102686) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 136351656640566) (lf 14027423944) (lf 14027423944)) (node (lf 1117025763797401780) (lf 17181139000) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 14161436819) (lf 819754092724666420) (lf 140753058463800) (lf 14161436819)) (node (lf 1466523) (lf 98967321215016) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 136353133035596) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 891809492369981448) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843359) (lf 774706000279355408) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 9150449846254446313516) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 698139315498287116) (lf 876647) (lf 876647)) (node (lf 3326231) (lf 1153003977508569102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 873778601320824964) (lf 3473755) (lf 8560027923010472411158) (lf 873778601320824964)) (node (lf 103915460010125) (lf 1008922871206674448) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 105565196386356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 137999715598372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 548880) (lf 1153049058962374692) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 8265096213702441074752) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672243) (lf 1130517868967493702) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237015) (lf 954868679756480547) (lf 1153049061244076102) (lf 1237015)) (node (lf 12953559221) (lf 7822338313941447966760) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 9298276022413756923988) (lf 6510321749) (lf 6510321749)) (node (lf 141304358969537) (lf 9076861008551869251592) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229502117) (lf 954855485616750608) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 116559775957036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 140749300678670) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 140747555143702) (lf 10000375941)) (node (lf 97318524510351) (lf 1144052852273938448) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 9371909858729212428340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 11812167736) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112161729912964) (lf 954849988058832926) (lf 140750643134532) (lf 112161729912964)) (node (lf 1107989974220161174) (lf 116558836432926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804653068487) (lf 7822338331533634011208) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363734) (lf 140754334384208) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985488019) (lf 1117002671837872200) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 1135030266232471756) (lf 9372081019704308629600) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3252619) (lf 1044931879969292300) (lf 3252619) (lf 3252619))) (node (node (lf 126456052433064) (lf 1144008871808172048) (lf 126456052433064) (lf 126456052433064)) (node (lf 4899528773) (lf 7822230230848925761582) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 936833944174329870) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 9076689875064563744782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 3375485) (lf 9076843001849941131286) (lf 1122439)) (node (lf 106114751766697) (lf 7379472335485979164702) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920481182422974478) (lf 9150485880549023481910) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16980533461) (lf 17181311131) (lf 16980533461) (lf 16980533461))) (node (node (lf 783713206178758790) (lf 963877533915988008) (lf 891820483057057848) (lf 783713206178758790)) (node (lf 1007677) (lf 9298275992726942973982) (lf 1007677) (lf 1007677)) (node (lf 6510256201) (lf 139651399532616) (lf 6510256201) (lf 6510256201)) (node (lf 1024123) (lf 140754334695542) (lf 1024123) (lf 1024123))) (node (node (lf 156134677839884) (lf 1117010368419266646) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 882790748243132424) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 792714907807285262) (lf 3293449) (lf 3293449))) (node (node (lf 97318121808009) (lf 12080021520) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416009) (lf 9150449847353957941294) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8560027921910960783380) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 1153030366190682132) (lf 548871)) (node (lf 97318390292645) (lf 918844280247222288) (lf 97318390292645) (lf 97318390292645)) (node (lf 630859) (lf 9298167915131978907694) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 1044920335768289302) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 98960543219728) (lf 7674728330355460833316) (lf 110512261111941)) (node (lf 31339638464533) (lf 7896017198347805163550) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511255) (lf 936856485035114564) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704425491) (lf 963877534721294388) (lf 8560181070686570725444) (lf 5704425491)) (node (lf 9224227824150015983770) (lf 100066832859176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 9372062994310682837068) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 936823494652919816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 900806791724777488) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1130493675819008012) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7305649321597894688782) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 891809493309505558) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1144030862041055248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 9150485879449511854132) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1130512369127571492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3020038157) (lf 138551552344080) (lf 114361021104184) (lf 3020038157)) (node (lf 65424633258007) (lf 9150449838557864919070) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832803989) (lf 9371900858127027437632) (lf 14832803989) (lf 14832803989)) (node (lf 140204444672215) (lf 1130533262130511942) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777031044682629126) (lf 12885450816) (lf 1153049061915164752) (lf 10256777031044682629126)) (node (lf 16980091061) (lf 9298077839840896450600) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9150593984532266614870) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 639588116658765836) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1026919682362613892) (lf 1116985074618007568) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172895966150788) (lf 9150548925446248644652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 698139315632504846) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 1044913185855307790) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 1153029266813255702) (lf 13221666949)) (node (lf 16040468655) (lf 7084306415907579953182) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898083468) (lf 9371954894725486215220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663150) (lf 108863463579718) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 1071965574777389126) (lf 25840603766799)) (node (lf 35737953558569) (lf 8265105202209998159902) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 9298077857433082495048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957162926262) (lf 1130538761970434152) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 9298275998224501112872) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 11812429947) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 1062926485121597452) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 954858784151683088) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 9297969756748374245422) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1130534357884059662) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 1153035863346249742) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 1153052356557783062) (lf 13355835527)) (node (lf 105564995944616) (lf 8264916051025648255006) (lf 105564995944616) (lf 105564995944616)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 16980582613) (lf 108862053597240) (lf 16980582613) (lf 16980582613))) (node (node (lf 44531361882121) (lf 1135014319756378152) (lf 1071964470836232248) (lf 44531361882121)) (node (lf 417835) (lf 7822194198753371848744) (lf 417835) (lf 417835)) (node (lf 12691900407449786155080) (lf 8265096220299510841420) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2056435) (lf 6051171642093026263048) (lf 2056435) (lf 2056435))) (node (node (lf 1279072875734794252) (lf 15033983072) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575601) (lf 7084369473998944649260) (lf 12953575601) (lf 12953575601)) (node (lf 6510321745) (lf 936833943771676680) (lf 6510321745) (lf 6510321745)) (node (lf 3162383) (lf 7674512145478718750734) (lf 3162383) (lf 3162383))) (node (node (lf 1044931881915941000) (lf 900819985864507408) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 1062934734143586324) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 891809493175287828) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 9076843000750429503508) (lf 1204357)) (node (lf 130303739125925) (lf 1117002666804314128) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 139649654702126) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1130534358420930582) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 109964249595920) (lf 8560181053094384680996) (lf 1006739467)) (node (lf 99517816152213) (lf 7084369466302363254814) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 1062957274601717828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12147925139) (lf 1135006070465912884) (lf 1153049061109858372) (lf 12147925139)) (node (lf 532541) (lf 8265006128515753967656) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 9371909876321398472788) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 8560172030501967134728) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274378863047984037892) (lf 1116979577059786768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 9371846803936382615596) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 137998104985612) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9076536752677232869390) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1071953478404653078) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1117015860944044048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 1130531060825522212) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81000834017446539126980612) (lf 878296495940796446) (lf 135251742343224) (lf 81000834017446539126980612)) (node (lf 11437512781245968695318) (lf 7822338308443889827870) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7986667591) (lf 123158187999296) (lf 7986667591) (lf 7986667591)) (node (lf 136905775308983) (lf 140750777180230) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282159251) (lf 1144019866924638272) (lf 1153056758496673872) (lf 12282159251)) (node (lf 4362592311) (lf 116559507521576) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 138552827412566) (lf 761933) (lf 761933)) (node (lf 9482770506747171569856) (lf 8559955859918876213260) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503581353) (lf 864785690750451728) (lf 15503581353) (lf 15503581353)) (node (lf 127008023060679) (lf 9298167914032467279916) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 96767426281486) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 7305793436785970806798) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3162487) (lf 8781541974282720559126) (lf 1006706695)) (node (lf 131403384971407) (lf 7895963155152276619294) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436399631) (lf 9298276004821570879540) (lf 5436399631) (lf 5436399631)) (node (lf 1990867) (lf 127555161251944) (lf 1990867) (lf 1990867))) (node (node (lf 81604190059559036492267526) (lf 1116999920575774750) (lf 1062963873080770640) (lf 81604190059559036492267526)) (node (lf 66524816023605) (lf 9371909846634584522782) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553853078) (lf 9298113886230101524552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440295481) (lf 1130534364192292972) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237141) (lf 1008922877850550356) (lf 1237141) (lf 1237141)) (node (lf 17114325175) (lf 95669054717996) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 698139315229851656) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 7674737324360576057356) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999369) (lf 1135002771930857488) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 100067235512366) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 738675560972320788) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 792716007721582612) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3383707) (lf 891809494249029668) (lf 1122313)) (node (lf 7717969971) (lf 9371720695450234617886) (lf 7717969971) (lf 7717969971)) (node (lf 5436416017) (lf 9150539923744552026166) (lf 5436416017) (lf 5436416017)) (node (lf 16711852213) (lf 138002668585016) (lf 16711852213) (lf 16711852213))) (node (node (lf 1225023080250851336) (lf 954857684640227372) (lf 1044943972181000248) (lf 1225023080250851336)) (node (lf 1548459) (lf 9297933724652820332584) (lf 1548459) (lf 1548459)) (node (lf 1549304248956272712) (lf 8265105227498765598796) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1711436586065690684) (lf 1152999579059339272) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1288081174635470870) (lf 16912449603) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17248559281) (lf 100067101294636) (lf 17248559281) (lf 17248559281)) (node (lf 17248821471) (lf 1062934733338279944) (lf 17248821471) (lf 17248821471)) (node (lf 3490065) (lf 675618013189423118) (lf 3490065) (lf 3490065))) (node (node (lf 11745468587) (lf 12214255632) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9150503890549486485550) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 1130538756333289492) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 1107982275289464852) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3293529) (lf 738672806019235862) (lf 1597575)) (node (lf 130304007577765) (lf 13690830864) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 140754333909014) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 116553870237712) (lf 8781587017975575740452) (lf 13624254603)) (node (lf 12685058213) (lf 9150404802561591132190) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 1130538759554515012) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 8781587036667273412678) (lf 14295408773)) (node (lf 8389107765) (lf 7822320299542938452008) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 9371954912317672259668) (lf 2056395) (lf 2056395)) (node (lf 141304359002361) (lf 1153030365385375752) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 95119098552453) (lf 810740295393411088) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 112161729380396) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 936833944040112140) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 936845489046421518) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 891795194289520662) (lf 9463472261)) (node (lf 1360147563759878158) (lf 16912449552) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 1130538757407031332) (lf 8523735147) (lf 8523735147))) (node (node (lf 112159649513604) (lf 900806791725080606) (lf 1044942877501489220) (lf 112159649513604)) (node (lf 135801968418967) (lf 9150503881753393463326) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 136352327729216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 1062963871671484496) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429708439) (lf 954873085252239432) (lf 1153056760375722092) (lf 14429708439)) (node (lf 4228309039) (lf 9298122875837170237480) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 138553498501216) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371))) (node (node (lf 12282355847) (lf 1008900880973791248) (lf 12282355847) (lf 12282355847)) (node (lf 1035937878814244998) (lf 139649520484396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876165) (lf 882790748645785614) (lf 1876165) (lf 1876165)) (node (lf 3424565) (lf 7674737325460087685134) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3342711) (lf 8781587010278994346006) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 9371702681051725103134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449862215) (lf 7822284278442500816950) (lf 7449862215) (lf 7449862215)) (node (lf 16309182643) (lf 130853696135278) (lf 16309182643) (lf 16309182643))) (node (node (lf 86871016292486) (lf 1144021518340046878) (lf 1108013063494090856) (lf 86871016292486)) (node (lf 11511308769138242404392) (lf 9371954882630858309662) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120885333) (lf 9371909869724328706120) (lf 8120885333) (lf 8120885333)) (node (lf 16712130793) (lf 140754334613612) (lf 16712130793) (lf 16712130793))) (node (node (lf 10067542152) (lf 1135023667417153620) (lf 10067542152) (lf 10067542152)) (node (lf 9371810785588483047582) (lf 7379508371979579588652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321431) (lf 96767426232328) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 1153049057351761932) (lf 3383707) (lf 3383707))) (node (node (lf 15637749925) (lf 900818886352863248) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 7527136368864564609070) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 85222083723284) (lf 1958119) (lf 1958119)) (node (lf 3408193) (lf 792723704303091732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 1071953479344177188) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 7822203200455068467230) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 15369674933) (lf 138004547862584) (lf 15369674933) (lf 15369674933))) (node (node (lf 10134659219) (lf 963865983540641827) (lf 1062963868517138488) (lf 10134659219)) (node (lf 1564843) (lf 9150368779262130241576) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 123158993305676) (lf 1007709) (lf 1007709)) (node (lf 17249050861) (lf 7674584199774221926408) (lf 17249050861) (lf 17249050861))) (node (node (lf 12819095695) (lf 1135043458626453624) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 7527136367765052981292) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 1130538755527983112) (lf 17248821457) (lf 17248821457)) (node (lf 3293461) (lf 8559964868217642598414) (lf 3293461) (lf 3293461))) (node (node (lf 15772016811) (lf 900825483422728208) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 9150539919346505515054) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 96767426347030) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342663) (lf 1044916484390191124) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 8707745989688981749780) (lf 155653)) (node (lf 59926403915789) (lf 1116998268757737488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 9371909855430677545006) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129196200) (lf 1130511268676403222) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13490004103) (lf 94562496643088) (lf 936838887815708708) (lf 13490004103)) (node (lf 31339638579237) (lf 9297942726354516951070) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097868) (lf 138550679928886) (lf 15034097868) (lf 15034097868)) (node (lf 1135040162306883764) (lf 17181925432) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 1108015258624950328) (lf 7748434236364146507923)) (node (lf 2056371) (lf 9297969753449839362088) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 138552156323916) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 936845488643768328) (lf 2089087) (lf 2089087))) (node (node (lf 1843393) (lf 783713199668314128) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 1130484879725854732) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 792723703900438542) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8781388851895389683734) (lf 1089541)) (node (lf 130304812884133) (lf 14227767312) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 9298023803242437673012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 882795697320525860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1597456) (lf 9076861023945032040484) (lf 1155085)) (node (lf 34638441930775) (lf 7822284265248361283614) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538391) (lf 1044943975603830854) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650327059) (lf 954868679756505152) (lf 9076861042636729712710) (lf 30238650327059)) (node (lf 12953559213) (lf 8265060171711282511912) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9372062998708729348180) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 1153056753664835592) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 810742502202318980) (lf 963862685005709328) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1107970729880502284) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 882783596854050830) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 7305793441184017317910) (lf 11074117765)) (node (lf 131403519221931) (lf 6346436652957855711262) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 123157382692916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 16845766712) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171471) (lf 954870333990141982) (lf 936857585956028486) (lf 1171471)) (node (lf 35737953558581) (lf 9150539910550412492830) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 7896125307828606435400) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968363702) (lf 1062977065811017832) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171532435) (lf 1135017070347386952) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 138555109113976) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 140749300662284) (lf 3260675) (lf 3260675))) (node (node (lf 126455515512966) (lf 819750793317302288) (lf 126455515512966) (lf 126455515512966)) (node (lf 57729259987013) (lf 7896017207143898185774) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1044920335231418382) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 1153030365788028942) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 1153049058022850582) (lf 13355786375)) (node (lf 97318457409704) (lf 7527046288075924013086) (lf 97318457409704) (lf 97318457409704)) (node (lf 12322920488879407054862) (lf 7822338321638029361206) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980533429) (lf 17181925552) (lf 16980533429) (lf 16980533429))) (node (node (lf 9346855575561) (lf 1008913530189774888) (lf 936856480001851448) (lf 9346855575561)) (node (lf 516147) (lf 9372062969021915398174) (lf 516147) (lf 516147)) (node (lf 8120967253) (lf 9298276015816687157320) (lf 8120967253) (lf 8120967253)) (node (lf 1040507) (lf 792710509358055432) (lf 1040507) (lf 1040507))) (node (node (lf 156136825323532) (lf 1135024766928781398) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926223028284) (lf 98967589650476) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587295) (lf 1130511267736879112) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 666610813934665742) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289445) (lf 1116991671687872528) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 1130517865612050452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 8707601874500905631764) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 954873077803057168) (lf 97318390292621) (lf 97318390292621)) (node (lf 876619) (lf 9371954891426951331886) (lf 876619) (lf 876619)) (node (lf 15906726091) (lf 1130531059885998102) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 105557613084688) (lf 8560172045895129923620) (lf 13490266249)) (node (lf 11363464596172608782372) (lf 8264952079822667284510) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14430150867) (lf 109964048269376) (lf 14430150867) (lf 14430150867)) (node (lf 69827109511223) (lf 1130517868833275972) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3556941829) (lf 1008913530995081268) (lf 1153030369411907652) (lf 3556941829)) (node (lf 1548349) (lf 9371765736944066543656) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9372081008709192351820) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 140746615619592) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 417827) (lf 918821190502694928) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 96767426265100) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7674584203072756809742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 936845489583292438) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 14362001424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 9298059832039456702516) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 936838892849070116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167521805) (lf 139646432993296) (lf 127555160834104) (lf 5167521805)) (node (lf 11437260579666835947542) (lf 9298023791147809767454) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14295802005) (lf 8265105220901695832128) (lf 14295802005) (lf 14295802005)) (node (lf 140204444672183) (lf 1071965573368102982) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777044238822162438) (lf 13087801408) (lf 9076861048134287851600) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 9371864816135868874792) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941)) (node (lf 141303956119745) (lf 1152999579327774732) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1026919682631049348) (lf 1134999473395925008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 1071934784022183950) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 131403519221903) (lf 7379454321087469649950) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747531) (lf 136351522422836) (lf 7449747531) (lf 7449747531)) (node (lf 139654017630382) (lf 138001998282822) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2080514063) (lf 10603749406) (lf 1107994371796418630) (lf 2080514063)) (node (lf 66524816023607) (lf 117658348077086) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 9371864833728054919240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372058511608756486326) (lf 140753058881640) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 13691805772) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114341567) (lf 9372062974519473537064) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 698134917183275016) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 140746884055052) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 1008901980485435408) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 7379517380278345973806) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1107970730014720014) (lf 7986798663) (lf 7986798663)) (node (lf 3309881) (lf 1153049057485979662) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3506557) (lf 1153056754604359702) (lf 1237127)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 9298077847537477845046) (lf 6510223437) (lf 6510223437)) (node (lf 16980582581) (lf 138001997414456) (lf 16980582581) (lf 16980582581))) (node (node (lf 1224988445433233416) (lf 810742495423397932) (lf 1107993268392067128) (lf 1224988445433233416)) (node (lf 11585104751533025017898) (lf 8264916056523206393896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1549291054145634376) (lf 116561923440716) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2056427) (lf 792711608869699592) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 7379517379178834346028) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 1130517864806744072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375377) (lf 8559955861018387841038) (lf 3375377) (lf 3375377))) (node (node (lf 1400875) (lf 918834384642424848) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9371846805035894243374) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757367775272) (lf 1130533258775068692) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260741) (lf 936845489449074708) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1153049057888632852) (lf 1597573)) (node (lf 130303739125901) (lf 1135017065582231568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 9372080992216517935150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 1107970730551590934) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 112155286593552) (lf 8781541981979301953572) (lf 5033271307)) (node (lf 12148170917) (lf 7896026205547059920926) (lf 12148170917) (lf 12148170917)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 1130533261996294212) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14295408787) (lf 1144013269854871604) (lf 9076861041537218084932) (lf 14295408787)) (node (lf 8389140541) (lf 105564391079976) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 123159530176596) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 1153029265873731592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414891845003001860) (lf 1134993975837704208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 7822338316140471222316) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 882790748511567884) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 96766553161742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 1107982275423682582) (lf 2483200005)) (node (lf 1433647) (lf 1135030259721961488) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 112162266251316) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1062939682415673380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 878297595452440606) (lf 17181311032) (lf 112711552835723)) (node (lf 11437512784544503578646) (lf 7896125284738862252062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 9150593972437638709312) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421719) (lf 140754334302278) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 918844280247222307) (lf 9076861061328427384936) (lf 14429642899)) (node (lf 4362592303) (lf 9150539916047970631720) (lf 4362592303) (lf 4362592303)) (node (lf 1024093) (lf 139652339056726) (lf 1024093) (lf 1024093)) (node (lf 1157564759124213952) (lf 8781316788803793485836) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12282306695) (lf 900814488306286608) (lf 12282306695) (lf 12282306695)) (node (lf 118210990497927) (lf 9371954890327439704108) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941733) (lf 138000521609230) (lf 1941733) (lf 1941733)) (node (lf 3506479) (lf 8560172033800502018062) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3228023) (lf 9076689879462610255894) (lf 1543577607)) (node (lf 12819226767) (lf 8264898036627138740254) (lf 12819226767) (lf 12819226767)) (node (lf 7449747471) (lf 9372080995515052818484) (lf 7449747471) (lf 7449747471)) (node (lf 1990835) (lf 138004279984232) (lf 1990835) (lf 1990835))) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 1071971072335528016) (lf 96217938911371)) (node (lf 66524279119913) (lf 123155906297886) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 9371900862525073948744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147449) (lf 1108015261108060268) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659209) (lf 14227767363) (lf 10134659209) (lf 10134659209)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 1040479) (lf 1130484879457419272) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 8560181039900245147660) (lf 3482023) (lf 3482023))) (node (node (lf 1333122668064743432) (lf 1144009971319816208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5436416069) (lf 9150404811357684154414) (lf 5436416069) (lf 5436416069)) (node (lf 1908967) (lf 96767426330644) (lf 1908967) (lf 1908967)) (node (lf 3522875) (lf 7674521155976508391444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541129293831) (lf 3408255) (lf 936845490522816548) (lf 22541129293831)) (node (lf 12282405043) (lf 7084333437505344225310) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 9298113876334496874550) (lf 6510223377) (lf 6510223377)) (node (lf 16980418773) (lf 127553751547960) (lf 16980418773) (lf 16980418773))) (node (node (lf 1225023080250834952) (lf 1008913530458210348) (lf 1107994367903711288) (lf 1225023080250834952)) (node (lf 1548443) (lf 6715398561528040243240) (lf 1548443) (lf 1548443)) (node (lf 1549304248956256328) (lf 117661435084876) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1711436586065559612) (lf 792716006916276232) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 1288081174635470862) (lf 16913031292) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1153027620231151792) (lf 9150404810258172526636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345474257) (lf 1130533257969762312) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522833) (lf 7231799294908138962958) (lf 3522833) (lf 3522833))) (node (node (lf 11611234443) (lf 1116992771199516688) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9371864819434403758126) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 140754333892628) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211591) (lf 140749300727828) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3342681) (lf 7231862349700968775702) (lf 1204363)) (node (lf 103915728511117) (lf 1117004865827602448) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 100067638165556) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 96768030367780) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 117653516083216) (lf 9076734923155465437220) (lf 11476787339)) (node (lf 12685058197) (lf 9297978755151535980574) (lf 12685058197) (lf 12685058197)) (node (lf 5704933397) (lf 9298077853035035983936) (lf 5704933397) (lf 5704933397)) (node (lf 113039213253971786519593046) (lf 140750642962500) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295670933) (lf 12214362166) (lf 9076734941847163109446) (lf 14295670933)) (node (lf 499757) (lf 7896107275837910876200) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 136353669906516) (lf 1663131) (lf 1663131)) (node (lf 141304359002337) (lf 8560226073697495678984) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905692598437) (lf 819747494782369808) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 9150503889449974857772) (lf 125908377247941) (lf 125908377247941)) (node (lf 1089999768121016514) (lf 1130517865075179532) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178789) (lf 1044931880103510030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 936831191234314262) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 17046683664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 9150539922645040398388) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 140748495478820) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 900827138461597726) (lf 1062957276011003972) (lf 918828891447050372)) (node (lf 12819292311) (lf 9371864810638310735902) (lf 12819292311) (lf 12819292311)) (node (lf 135804116164807) (lf 138551351017536) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 1130533262801600592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159239) (lf 963880277192015907) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 9371909852132142661672) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 139653010145376) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 7674584201973245181964) (lf 3187075) (lf 3187075))) (node (node (lf 15503646895) (lf 11543085072) (lf 15503646895) (lf 15503646895)) (node (lf 8486466154191170060422) (lf 9298276000423524368428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876133) (lf 1130511268139532302) (lf 1876133) (lf 1876133)) (node (lf 3506485) (lf 8560181040999756775438) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 9076734915458884042774) (lf 4764917767)) (node (lf 97318524526761) (lf 6420241643651337650206) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449665551) (lf 8265006136212335362102) (lf 7449665551) (lf 7449665551)) (node (lf 16980582643) (lf 138004682637422) (lf 16980582643) (lf 16980582643))) (node (node (lf 95667109314694) (lf 819747494782369827) (lf 1108015262517346412) (lf 95667109314694)) (node (lf 11511308769138242388008) (lf 136350046027806) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510272585) (lf 123158724870216) (lf 6510272585) (lf 6510272585)) (node (lf 141303956300009) (lf 1108016360619688046) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302683) (lf 14362001443) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 138000521560072) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 9076861010750892507148) (lf 3178761) (lf 3178761))) (node (node (lf 11879653513) (lf 918833285130780688) (lf 11879653513) (lf 11879653513)) (node (lf 4899512329) (lf 7822284274044454305838) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 137998641856532) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 738671706507608084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3539327) (lf 1107982276363206692) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 9150593966940080570422) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135043461781422292) (lf 130852286480440) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 1071971067906097208) (lf 12013707411)) (node (lf 1564827) (lf 9371729708147047514152) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 9150593979034708475980) (lf 778315) (lf 778315)) (node (lf 17249050845) (lf 1153011673687425032) (lf 17249050845) (lf 17249050845))) (node (node (lf 14966579343) (lf 1144050657881211000) (lf 14966579343) (lf 14966579343)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 140747891343368) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162391) (lf 8707538820807587446798) (lf 3162391) (lf 3162391))) (node (node (lf 15771984011) (lf 918839882200645648) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 9298113871936450363438) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835670185) (lf 138000521674774) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375437) (lf 1062930883168108564) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 8781532965983954173972) (lf 155655)) (node (lf 11068316684945203691532) (lf 1135012667535654928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 123156980039726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020815994978472) (lf 1130512368188047382) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11342520453) (lf 95662008287248) (lf 140748494667812) (lf 11342520453)) (node (lf 31339638579221) (lf 9371729702649489375262) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034097864) (lf 7527172407557188288576) (lf 15034097864) (lf 15034097864)) (node (lf 1135043460841767092) (lf 891820488761327684) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1220629) (lf 918833285130903604) (lf 140753461166136) (lf 1220629)) (node (lf 1400987) (lf 7822239234749645635624) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 139651667968076) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 1044931879700856840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033958558) (lf 810734797835190288) (lf 15033958558) (lf 15033958558)) (node (lf 1613893) (lf 9371810775139363586092) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 698140415009931276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 738668407972724750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539291) (lf 96767090032662) (lf 872488965)) (node (lf 130303739076749) (lf 1117009263874179088) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 9371810779537410097204) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1130511269615927332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 136347495456784) (lf 107763951239224) (lf 1140957195)) (node (lf 65425170178103) (lf 7896071241543333707806) (lf 65425170178103) (lf 65425170178103)) (node (lf 14832804037) (lf 9150539929242110165056) (lf 14832804037) (lf 14832804037)) (node (lf 136905775538359) (lf 1130531063107223622) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371475) (lf 963875879145463872) (lf 1153056757825585222) (lf 47830836371475)) (node (lf 16980123837) (lf 112161460944936) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9372081013107238862932) (lf 8389402717) (lf 8389402717)) (node (lf 141304224751841) (lf 6051171644292049518604) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1026919682631073957) (lf 1008898681950502928) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 140747891376140) (lf 7315693637) (lf 7315693637)) (node (lf 3375401) (lf 891790796243009550) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 8560172038198548529174) (lf 13221601413)) (node (lf 12819243183) (lf 6420223629252828135454) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 9150593965840568942644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 107763951951940) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 17043571204107) (lf 963857187447791646) (lf 1044943977013116998) (lf 17043571204107)) (node (lf 31339772813353) (lf 9298113863140357341214) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068439) (lf 112163608428616) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968232630) (lf 1130533264412213352) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145171) (lf 954875276826345539) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 136350717116456) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 139654620758136) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 882782497342423052) (lf 3285391) (lf 3285391))) (node (node (lf 126456052383878) (lf 864786790262095888) (lf 126456052383878) (lf 126456052383878)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1062934733740933134) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 8560226076996030562318) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 9076861016248450646038) (lf 10134610055)) (node (lf 105564995961004) (lf 7822194193255813709854) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407022094) (lf 8265060179407863906358) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16309199029) (lf 107762541953080) (lf 16309199029) (lf 16309199029))) (node (node (lf 44531361898509) (lf 11274838056) (lf 1044942872669356088) (lf 44531361898509)) (node (lf 516139) (lf 9372080983420424912926) (lf 516139) (lf 516139)) (node (lf 8120868937) (lf 9372062992111659581512) (lf 8120868937) (lf 8120868937)) (node (lf 2072827) (lf 630578718380752904) (lf 2072827) (lf 2072827))) (node (node (lf 156136825651220) (lf 1144031966183538774) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028280) (lf 9297969755648862617644) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 891797947497889800) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7231790287708884205582) (lf 3195149) (lf 3195149))) (node (node (lf 128104447385737) (lf 1135006070465789968) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028745) (lf 7896107279136445759534) (lf 7047028745) (lf 7047028745)) (node (lf 13282196222757368004648) (lf 1044920335634071572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178821) (lf 96766955814932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1153035863748902932) (lf 1106053)) (node (lf 130304007577771) (lf 963880277192015888) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 136351119769646) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1062934734277804054) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 109955994902544) (lf 8707745998485074772004) (lf 900812293645844612)) (node (lf 11363464596172608782356) (lf 98966650126366) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16309199059) (lf 9150485886046581620800) (lf 16309199059) (lf 16309199059)) (node (lf 66528440279095) (lf 1044942876092203076) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 5704687637) (lf 12080144436) (lf 8560226106682844512324) (lf 5704687637)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 117661971955796) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 7305793433487435923464) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 954849988058529808) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 138000521592844) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8560027918612425900046) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1044931880640380950) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1117010363385823248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 9371846808334429126708) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 1130517866685792292) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 139651063988240) (lf 129754184122424) (lf 42334217707533)) (node (lf 11437512784544570728498) (lf 9371810767442782191646) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 990909030104334484) (lf 117660629778496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440087) (lf 1130534361642156102) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 84023517546408279781031942) (lf 1135012667535679552) (lf 1153051260938453072) (lf 84023517546408279781031942)) (node (lf 1135012671898681516) (lf 7896161319033439420456) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761941) (lf 9371954913417183887446) (lf 761941) (lf 761941)) (node (lf 1157564759124410592) (lf 792714907673067532) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12282355881) (lf 1144006672784883728) (lf 12282355881) (lf 12282355881)) (node (lf 5839069255) (lf 123156845821996) (lf 5839069255) (lf 5839069255)) (node (lf 1908965) (lf 738668412469018638) (lf 1908965) (lf 1908965)) (node (lf 3359023) (lf 1107963581578018830) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 8560181045397803286550) (lf 7231862348606289805445)) (node (lf 11745452175) (lf 7527028273677414498334) (lf 11745452175) (lf 11745452175)) (node (lf 6376005703) (lf 138550545711156) (lf 6376005703) (lf 6376005703)) (node (lf 1144045712696983726) (lf 114361021718608) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154255887) (lf 13087522846) (lf 140750777352262) (lf 3154255887)) (node (lf 66524279136297) (lf 9150548917749667250206) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 7896161336625625464904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 140754334580840) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145159) (lf 1135019269370642508) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 9372080988917983051816) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 1130480481410842632) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 11677319184) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028807) (lf 7896026214343152943150) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 140747891392526) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 9076861011850404134926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 96768029556772) (lf 13355901063)) (node (lf 3691421747) (lf 9150359766565317345310) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 8265096208204882935862) (lf 5436448785) (lf 5436448785)) (node (lf 16711983317) (lf 114359611818040) (lf 16711983317) (lf 16711983317))) (node (node (lf 10035389073414974177288) (lf 900827139401121836) (lf 140750642249784) (lf 10035389073414974177288)) (node (lf 1564861) (lf 94569274638376) (lf 1564861) (lf 1564861)) (node (lf 1549304248956272724) (lf 9150539935839179931724) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072701) (lf 639585917635510280) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580368977934) (lf 1144037463741677664) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559217) (lf 7822239236948668891180) (lf 12953559217) (lf 12953559217)) (node (lf 141302345490641) (lf 1044920334828765192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408145) (lf 6051207674188580175886) (lf 3408145) (lf 3408145))) (node (node (lf 3154485291) (lf 954863182198259728) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 8265060175009817395246) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757233557544) (lf 1071941933398343700) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293509) (lf 1044931880506163220) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 9076861015148939018260) (lf 1138823)) (node (lf 103915728511141) (lf 1144024264971190288) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 7379517383576880857140) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130538756467507222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 112155286855696) (lf 8560226089090658467876) (lf 9597722763)) (node (lf 12148170901) (lf 8264961087021922041886) (lf 12148170901) (lf 12148170901)) (node (lf 16309182611) (lf 8265060184905422045248) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162423) (lf 1071964473856475204) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117110136283283) (lf 900827140072210486) (lf 1153056757691367492) (lf 117110136283283)) (node (lf 4094074925) (lf 9371810772940340330536) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 9150593983432754987092) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 7674737322161552801800) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274414894044026257412) (lf 1144001175226662928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7896125292435443646508) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 891797947766325260) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 882802293517877262) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 140749300744214) (lf 4630683653)) (node (lf 1360121175480811534) (lf 1144037459110920208) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 130306960662733) (lf 9150503893848021368884) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413527748780) (lf 1071946881670430756) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112711552835717) (lf 810734798842003486) (lf 891820490170613828) (lf 112711552835717)) (node (lf 12282388631) (lf 8265060166213724373022) (lf 12282388631) (lf 12282388631)) (node (lf 7986667543) (lf 9298167925027583557696) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421687) (lf 1044949473161969744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546503) (lf 918844288233209928) (lf 1153056760107286632) (lf 10671546503)) (node (lf 4362592287) (lf 8265105207707556298792) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 9372062999808240975958) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758855778496) (lf 1153003977374351372) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15503646889) (lf 918828887084204048) (lf 15503646889) (lf 15503646889)) (node (lf 1035945575462789314) (lf 136350985551916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 85221681070094) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 8781532962685419290638) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 1153030366324899862) (lf 4764803079)) (node (lf 16040583343) (lf 92369580261406) (lf 16040583343) (lf 16040583343)) (node (lf 7449698375) (lf 7379562420672666271798) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 129754184507500) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 1107999869354557520) (lf 96217938911367)) (node (lf 66524816023593) (lf 9150593953745941037086) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510272597) (lf 9150548940839411433544) (lf 6510272597) (lf 6510272597)) (node (lf 8121032761) (lf 1108015258960576620) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237129) (lf 14228676692) (lf 1237129) (lf 1237129)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 778271) (lf 738675560167014408) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 8560226075896518934540) (lf 3514795) (lf 3514795))) (node (node (lf 11879653541) (lf 819754091852234768) (lf 11879653541) (lf 11879653541)) (node (lf 57729796874309) (lf 9371765740242601426990) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 96766956363796) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 8559964871516177481748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 1044931881579905060) (lf 40133315338247)) (node (lf 12148170899) (lf 7379481342685233922078) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 8265105215404137693238) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980418741) (lf 138004279394360) (lf 16980418741) (lf 16980418741))) (node (node (lf 1204243) (lf 13087637548) (lf 140750776483896) (lf 1204243)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9150548943038434689100) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 1153003977105915912) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671546511) (lf 17046683715) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 1071941932593037320) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 7305586271203111387150) (lf 3195157) (lf 3195157))) (node (node (lf 15772000427) (lf 1135007169977434128) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 8265096203806836424750) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 738675561106538518) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260743) (lf 882786895388934164) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 7305649325995941199894) (lf 1597579)) (node (lf 130304812916909) (lf 1135019264605519888) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 138000521789476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 117660831105040) (lf 1153035864822644772) (lf 13624270987)) (node (lf 12148056213) (lf 9371765731446508404766) (lf 12148056213) (lf 12148056213)) (node (lf 46734814781461) (lf 9371864829330008408128) (lf 46734814781461) (lf 46734814781461)) (node (lf 113039213253971786519593014) (lf 140754334285892) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 117110136283269) (lf 1135014320695902262) (lf 1153035867104346182) (lf 117110136283269)) (node (lf 8389107757) (lf 109962437656616) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 138552693194836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 1153035862943596552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517145063557) (lf 900812289282998288) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 9371864818334892130348) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1044920335097200652) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 1071953477867782158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 1044917583901818902) (lf 11074084997)) (node (lf 1360147564766552078) (lf 1135043453861691408) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 130305886822541) (lf 8265105214304626065460) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182190) (lf 140754334023716) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112161729912970) (lf 918821190502998046) (lf 1071964475265761348) (lf 112161729912970)) (node (lf 16577454263) (lf 7896161313535881281566) (lf 16577454263) (lf 16577454263)) (node (lf 118211661586583) (lf 139650862661696) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 1130534362313244752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 123156577386536) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 9298276029010826690656) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 96766418944012) (lf 3195139) (lf 3195139))) (node (node (lf 15503581319) (lf 1116987273641295888) (lf 15503581319) (lf 15503581319)) (node (lf 1035945575395639430) (lf 9372062976718496792620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 891797947900542990) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 8707754993589701623822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 1153035863883120662) (lf 9597689991)) (node (lf 106114751783085) (lf 6641602572536254922782) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054918) (lf 105565330604086) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16712098005) (lf 135251742646390) (lf 16712098005) (lf 16712098005))) (node (node (lf 95668115988618) (lf 900827139132686376) (lf 1108016362028974190) (lf 95668115988618)) (node (lf 516157) (lf 138549069316126) (lf 516157) (lf 516157)) (node (lf 8120967255) (lf 136352864600136) (lf 8120967255) (lf 8120967255)) (node (lf 17249018089) (lf 140754334629998) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 85221278416904) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 5534689832924518449166) (lf 3211529) (lf 3211529))) (node (node (lf 15637815465) (lf 954862082686615568) (lf 15637815465) (lf 15637815465)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023655) (lf 1130511268542185492) (lf 2023655) (lf 2023655)) (node (lf 3473729) (lf 7305649324896429572116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083120300038) (lf 86865915133968) (lf 140749300858916) (lf 9740205152083120300038)) (node (lf 16308920467) (lf 8264925058224903012382) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 9298167919530025418806) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135043461781422260) (lf 138004682096696) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 12013723795) (lf 11677491246) (lf 1107999865461932088) (lf 12013723795)) (node (lf 2056383) (lf 7379508369780556333096) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 9298167931624653324364) (lf 680011) (lf 680011)) (node (lf 17249050813) (lf 96766150508552) (lf 17249050813) (lf 17249050813))) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 140754333794312) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 8781325797102559870990) (lf 3211543) (lf 3211543))) (node (node (lf 1053937981860438154) (lf 954868679756480528) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 936859236700815496) (lf 9371900848231422787630) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129425608) (lf 85222217941014) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391821) (lf 1071938082557067284) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286727) (lf 3440975) (lf 7674737328758622568468) (lf 286727)) (node (lf 11068532865973856059404) (lf 1144019866924613648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1130517865746268182) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 107214061027344) (lf 7305793448880598712356) (lf 13490004101)) (node (lf 29140480991253) (lf 7084360459103108497438) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 7822320312737077985344) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 1130512371275055172) (lf 2023543) (lf 2023543))) (node (node (lf 3556941843) (lf 954870335466537012) (lf 7674737355146901635140) (lf 3556941843)) (node (lf 2056363) (lf 8264961092519480180776) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 9298276018015710412876) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 140749300629512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 819741997224149008) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 7231862345302922264590) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 882802294054748182) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1135023662652096528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 7896107282434980642868) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 891802896575283236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140957189) (lf 138546787147792) (lf 108863462883384) (lf 1140957189)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672231) (lf 1062958374113345606) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47832447049751) (lf 1008913531800387648) (lf 9076843033735778336848) (lf 47832447049751)) (node (lf 12685058221) (lf 9150503887250951602216) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 123159664394326) (lf 794717) (lf 794717)) (node (lf 141304224751809) (lf 792711609138135052) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026915284316102788) (lf 11274616848) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670170696942895236) (lf 117659287601196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 140754333827084) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 936826793187803150) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 8781532967083465801750) (lf 11074183301)) (node (lf 11879702671) (lf 6715371534432717832222) (lf 11879702671) (lf 11879702671)) (node (lf 8707854107422429315212) (lf 9298167918430513791028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 138001864065092) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17043571204103) (lf 963877533244899358) (lf 1062958375522631750) (lf 17043571204103)) (node (lf 66524279136309) (lf 9371900839435329765406) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 9150503904843137646664) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 1130534363923857512) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488007) (lf 1008918479804039244) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 138549740404776) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 139654889193596) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 936825693676175372) (lf 3293443) (lf 3293443))) (node (node (lf 126456052433030) (lf 918829986595848208) (lf 126456052433030) (lf 126456052433030)) (node (lf 5436416071) (lf 98967723868206) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 1071941932995690510) (lf 7986864231) (lf 7986864231)) (node (lf 3211577) (lf 8781587005880947834894) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1171591) (lf 3441021) (lf 1153051257046138902) (lf 1171591)) (node (lf 105564995961000) (lf 7895981169550786134046) (lf 105564995961000) (lf 105564995961000)) (node (lf 12322920488879004368910) (lf 112162400469046) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980582629) (lf 138001863180344) (lf 16980582629) (lf 16980582629))) (node (node (lf 44531361898505) (lf 13087604776) (lf 1062957271447273528) (lf 44531361898505)) (node (lf 1007679) (lf 7527046293573482151976) (lf 1007679) (lf 1007679)) (node (lf 8120967241) (lf 9372081006510169096264) (lf 8120967241) (lf 8120967241)) (node (lf 2089211) (lf 1152998479547695112) (lf 2089211) (lf 2089211))) (node (node (lf 156136825651212) (lf 15033172035) (lf 156136825651212) (lf 156136825651212)) (node (lf 175926223011896) (lf 9371756731943835041836) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510338129) (lf 1130512367248523272) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 7305577264003856629774) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289417) (lf 1144013269854748688) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 109962840309806) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 1130531059751780372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195205) (lf 882802293920530452) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 8707908119275567382548) (lf 1138821)) (node (lf 95119232770189) (lf 13422362640) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 138550143057966) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1071941933532561430) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 109955995164688) (lf 7674737337554715590692) (lf 1138699)) (node (lf 11363464594523139899412) (lf 9371756724247253647390) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 66528440148023) (lf 1130531062973005892) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10182981059645083369476) (lf 13087703092) (lf 1153035866970128452) (lf 10182981059645083369476)) (node (lf 4362575917) (lf 7527136365566029725736) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 9298122900026426048596) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 7674728314962298044424) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078370853) (lf 10603446288) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 9298059827641410191404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 85221546852364) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8781388847497343172622) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 1062946279149895702) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 15033171984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7822338320538517733428) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 1044925283906158628) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5167751181) (lf 878294296917508126) (lf 130853695766584) (lf 5167751181)) (node (lf 93696104730989123407855638) (lf 109961766567966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 1130538759688732742) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 1153052360450097232) (lf 10671546515)) (node (lf 1564735) (lf 8265096200508301541416) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 136353804124246) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124410560) (lf 666609714423037964) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 11745435783) (lf 810742494416699408) (lf 11745435783) (lf 11745435783)) (node (lf 98531217821732469624815622) (lf 9150593961442522431532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130493675953225742) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 140747018272782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8707754997987748134934) (lf 1105927)) (node (lf 16040452267) (lf 7822176178857304195102) (lf 16040452267) (lf 16040452267)) (node (lf 7449747527) (lf 139650057355316) (lf 7449747527) (lf 7449747527)) (node (lf 2023667) (lf 138002669371472) (lf 2023667) (lf 2023667))) (node (node (lf 3154370575) (lf 1116979577060089886) (lf 1044949474571255888) (lf 3154370575)) (node (lf 35737953542185) (lf 9298122870339612098590) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 9150539933640156676168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147497) (lf 1071986464089030764) (lf 8121147497) (lf 8121147497))) (node (node (lf 7896026205551422750854) (lf 963886881576763476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 7822203208151649861676) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 698136016694919176) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 7674728317161321299980) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 1116988373152940048) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 8264961095818015064110) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 698140415546802196) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 9076870019049658892302) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3359103) (lf 882802294994272292) (lf 1630343)) (node (lf 3691405331) (lf 9297933719155262193694) (lf 3691405331) (lf 3691405331)) (node (lf 6510223433) (lf 116560447045686) (lf 6510223433) (lf 6510223433)) (node (lf 16711983285) (lf 114357464334392) (lf 16711983285) (lf 16711983285))) (node (node (lf 1225023080250851340) (lf 918841537910636588) (lf 936857579513495608) (lf 1225023080250851340)) (node (lf 1548467) (lf 9150359772062875484200) (lf 1548467) (lf 1548467)) (node (lf 1549304248285167688) (lf 9371900864724097204300) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1711436586065690716) (lf 8559928836122088685576) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1288081172555022350) (lf 16643981379) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17248559293) (lf 8264961094718503436332) (lf 17248559293) (lf 17248559293)) (node (lf 15101321425) (lf 1130531058946473992) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 792716007318929422) (lf 3457297) (lf 3457297))) (node (node (lf 3020251147) (lf 1008906378532012048) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614601) (lf 112161863598126) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1130534358286712852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 1071953478270435348) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 792723704437309462) (lf 1204359)) (node (lf 97318390243469) (lf 954875276826345488) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 7527091336166825705524) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 140747891458070) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 112163272884240) (lf 8707800041680603316260) (lf 11476770955)) (node (lf 103915996881045) (lf 100066161770526) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 112163071557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 963870381587324982) (lf 8560226107782356140102) (lf 12147925125)) (node (lf 499765) (lf 7527172394363048755240) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 9298167936022699835476) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 8560181037701221892104) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 783718697226534928) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 8265060173910305767468) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 891809492772634638) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 882787994900561942) (lf 4630814725)) (node (lf 1360147564766552106) (lf 16643981328) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 819741998096760862) (lf 936856486444400708) (lf 94567463469188)) (node (lf 16577388723) (lf 112160789856286) (lf 16577388723) (lf 16577388723)) (node (lf 65426780905495) (lf 9371954901322555981888) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1130531063778312272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282224791) (lf 954873077803057187) (lf 9076870070726705397868) (lf 12282224791)) (node (lf 8523358271) (lf 117659019165736) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 136354475212896) (lf 15101305037) (lf 15101305037)) (node (lf 1157563659344150720) (lf 792723703766220812) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 15503532167) (lf 954857684640038928) (lf 15503532167) (lf 15503532167)) (node (lf 963880284776317062) (lf 138550008840236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 137998239203342) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 9076680867865308987406) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3309943) (lf 8560226081394077073430) (lf 1543626759)) (node (lf 16040452239) (lf 9150341752166807830558) (lf 16040452239) (lf 16040452239)) (node (lf 7449698319) (lf 7527136373262611120182) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 138004548419692) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 1144001175226966046) (lf 140751448440912) (lf 783713206178758790)) (node (lf 11511308765289750364200) (lf 9298167906335885885470) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5839167561) (lf 9298122893429356281928) (lf 5839167561) (lf 5839167561)) (node (lf 17249018103) (lf 1130538762238869612) (lf 17249018103) (lf 17249018103))) (node (node (lf 1220745) (lf 1117009268907638868) (lf 1220745) (lf 1220745)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1130493675550572552) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 1153035863212032012) (lf 3547567) (lf 3547567))) (node (node (lf 11342749833) (lf 864790088797028368) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 138000521658388) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1153003977911222292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3473791) (lf 1062946280089419812) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 117659958689846) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980287669) (lf 129752774836280) (lf 16980287669) (lf 16980287669))) (node (node (lf 1543675923) (lf 810743594935025710) (lf 1044949469739221048) (lf 1543675923)) (node (lf 1564851) (lf 95668786282536) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 9371909871923351961676) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 792723703497785352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 1130534357481406472) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 7674521152677973508110) (lf 3277077) (lf 3277077))) (node (node (lf 11745452171) (lf 1144014369366392848) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 116559910174766) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 1130493676490096662) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 936830091722686484) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 7674584207470803320854) (lf 1597587)) (node (lf 130304007577741) (lf 1144026463994478608) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 90170355810340) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 123158389325840) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 846776247694688404) (lf 7379562407478526738462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5704818709) (lf 7896161332227578953792) (lf 5704818709) (lf 5704818709)) (node (lf 113038991888536552793096246) (lf 936857584546742342) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 954862087049461892) (lf 918839882200670272) (lf 9076843028238220197958) (lf 954862087049461892)) (node (lf 1024061) (lf 9150485872852442087464) (lf 1024061) (lf 1024061)) (node (lf 1810525) (lf 139652204838996) (lf 1810525) (lf 1810525)) (node (lf 141304358969569) (lf 1153049057083326472) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517413499013) (lf 918826688060915728) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 8265096202707324796972) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 1107982274886811662) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 1107967979624529942) (lf 13221568645)) (node (lf 11879702699) (lf 1144050653250650128) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 117659824472116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 11812429880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 918841536971112478) (lf 1107993272284790852) (lf 918828891447050372)) (node (lf 16577388695) (lf 8265096195010743402526) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164759) (lf 9372081002112122585152) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 1130538760359821392) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 9150593959243499175976) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 9372063005305799114848) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 936845488912203788) (lf 3219847) (lf 3219847))) (node (node (lf 100067236446342) (lf 1135001672419213328) (lf 100067236446342) (lf 100067236446342)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130512367651176462) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 8781541969884674048014) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 106114751783081) (lf 7084324430306089467934) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322848423588385046542) (lf 109963377180726) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16712097973) (lf 138005219508342) (lf 16712097973) (lf 16712097973))) (node (node (lf 95668115988614) (lf 963862685005709347) (lf 140753998577782) (lf 95668115988614)) (node (lf 499755) (lf 139648580960286) (lf 499755) (lf 499755)) (node (lf 8120885321) (lf 138551887888456) (lf 8120885321) (lf 8120885321)) (node (lf 140754200477928) (lf 140753998405750) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 7896017206044386557996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 137997836550152) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 6051198666989325418510) (lf 3260681) (lf 3260681))) (node (node (lf 15637749897) (lf 1008905279020367888) (lf 15637749897) (lf 15637749897)) (node (lf 7047094345) (lf 105564793733166) (lf 7047094345) (lf 7047094345)) (node (lf 1892551) (lf 891797948303196180) (lf 1892551) (lf 1892551)) (node (lf 3506497) (lf 7674584206371291693076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300036) (lf 107212987154448) (lf 882795691481956388) (lf 9740205152083120300036)) (node (lf 1089971177462849682) (lf 95668115193886) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123159329734856) (lf 9371954895824997842998) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135043461781291188) (lf 138005219033144) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 14161207443) (lf 1144021519413788718) (lf 140751447654456) (lf 14161207443)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 9371954907919625748556) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224522429) (lf 882802293115224072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1581215) (lf 756691601501437968) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 698136016963354636) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 9076473702282449567758) (lf 3277079) (lf 3277079))) (node (node (lf 1417261) (lf 1008911876090232848) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 117659421818926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425576) (lf 137998776074262) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457357) (lf 140747420925972) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p40174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc3c5c5df07791d9e2ef81c68eaf0cec19c8a7d15aa07c4163918f15151bde37b832306e609741308af48def05fc534469b8fce217c3e346938a6e11f4220468d86460dca20bc8550ecd102e2e091be8563102c20b84fb09ee0b9c16e80e900ea0154028869b0d261bdc3ab91ed101a1bd419c833d05c60b74029805500a20024000886110d61d643aa87bd10061e2c158846502ca1a3424f863d07124684424480d89fa13ec27b82e705ba014c02a800500021b4c16386f310c221ac3ac8755101a1e2c425480795b205fc65b46f78d36105c203838506620cf416e80e900ea028c02a80510dee201c3ab91cb23bb33e438d8d02a397472c8f791d71a712cae4388802900f477459546f780ea105c349869b09f613dc203838506620cf416e80e900e6028c029805500a20024002800123ce201c37b82c70eb21e0c0b2849f0712043c3f58777909a1dda423c855108d47ce0ec81c4a3e3193c33d51ef9a7218a45d651e7a3ba33fc0c18c9ca3bb34ec29b844108fa33828e5c579182714dc220484b8972212c0b24b2b99fe342c3948c9c954b4734275484b893e043c2758741a3961dd2349c075082e1a6c3e1849f05ba13dc074833d067213ec27e840b0d260a943a087590f0605923a0c05300aa014400480011006203423284b909e2204c40a873b0e7e21243f3863d0afa0e2a37bc4fb15491a4e03a84170d361f0c24f840b09fa13ec27b82e705c60b7434985a50e821bdc43587550f1605923a0c2e309f6105c34d80750f86127c27b8331067a0cbc16e80e900a601540288b2b02ca1e0c3ac87bd10060ac423286870c6e1d04373884b0e2e156c65847418e8232f2403c33b100e156c2b18ad296570b8c27d84170d3601d43e1849f09ee101c1c2833b06720cc419e832f05ba03a403980a300a60154028875702ca1e0c3ac87bd10060ac423286870c6e1c445958c12a38f14e419491538dca1c023e1c009000213cc8e683888d33217c3f3469380ea014c02a800900020e2c3f3873f102a13c43e186990d26454a3c2c5df03891a6e20b84fb09ee0b74074807500120014000869b09c60e243f587450eee471c028805501d2479c34dc40b082e13f427d84f705ba03a403a805300aa1a6c152856b105220ac3ac874f101a1e148ee51ed801200042d2861b0716211c42a87e8954b200c4068aa50c6e119234dc07523ca1a6a8e3c2c7021e471a8f5d1951055479e000841700ea002427183890fca1cec42491eb09f613dc171805323cd47ae20584fb09ee0ce419e868d0ad618f4416846523d31d4c40447a990ca1ea28f3c2b10f7a47963ac91e3905215aa8f0c56b0dea214e8b4882a8f870ac43e184b88d370ce419e82e300a6015402887bd10060ac434d846490971c743908d428e8335143938d468d37002400085c70c7a2124425873b0e821f94429838b071215fc26a869a901f1d44407481186fe131c1de47c3902220c43e148078dce0cbc17187130e2a1a1c31b82b108ca1f0442d8806959f188c2cd4aa589fa13ec19d833906620cbc37387110e2a1a1c2af856309722a945678a5114f60c948efc25f06e5477625c91d1093e05928edc009000e00042d4838b032647663f688270f41304e60991d7193a05fc55d51d78a7e111a609ccbf18262d345df825f23ab0c8c8d151d38bf610128e8c00900020e248e7c4ef239b1f9c8e5c85f102947263dc885b0f0d454e004800700020e2c2c291530fc9471e2b591c590562fce3a7878502c92cae0b287570f0e1d443dc828d238a2fcc5ce8b2b193a471c61b51c5a38a32fc3148b84a38b472431491c5177947266098b4d177e314c8e3c25f03e2463a8e2c6290cd62d9a8e1c5fb0dbd1c463738710a3832b943148a70a37f002400085a1071617a48dec7e710be20ea3b9c15b02be03623abc0a9228e03bc27a84f70ee61d5c22f51bb86321bca8dcc6090c5946de2e785fca36b07c431391b3833608a2302c5870d85180e30185870c0946c62c885950c8546be2c385890c8546b61138309031a09ac14551aba29221aa8d4c0a30c2e468a8d3c86f10c1469618b91748eaf1d5c40551a383e208b28d0c85d0fc9467e207851ca33b0174046800f01b145d63709174a3370cc48bb51998ea61dbc07751978fb246564328784a32745ec1af47718fbe03bc3aa8770a3230c9c0f8825b032e463c21b8228a31f065c1938226a31b1f643dbc8650f6d462e1c083830a3922464488020a31302d40cf822ea30f26cc5309181019629828c2c27322fd460e06591818aaa45928bfc1f1064e0c228bec53302c945ee8b487d8a2f3065c1334bcb86660cc45e5517784da0aba8bac5330de5192e2dc83a68c9319242c7864a81bb037400a80dea2e721ec8b8c35f0fc31d5c3f0516f8e7620d42c2516ba2d61c228b6c84f10ed45ae43b87b1909e1ec23d6c8710f5903e607c8020a2d32194431516780ba03628b2c33522c70d8c8b0c17322bf1f5c8aec8710f1d456e0b9915990f2455e418879690df21c44375155864e08a28a9c85d106945461b1914f90de21c43eb514d8666452e188836301521f7c0b391498eaa1e2a8a3c0a902ce451607791438f0a21943b64b9ba2862e6c05589bca28702a40578a1a86cf151c2b5436586ce0b741b251418a4e0c440b2513f8a960cd40b8513d881a10fa89dc46b1a01) (ReplayFast.packedGroup 6 0x20260c08485082a0e14038804f1012218c1a9815b048e05f42b0881090c70e14038804f109704e4408c427036207748d08400901301cc03a805300aa0144027878f11611e5e36a90248f1f05d409c880d1f2d1bde05486f68eb30dfc1dc46f782020a8407480a30dee0aca3a9c1dd084d1bde29b838500e601d402a805100e2013c3a986f708820e0420780d91f72177c0e283b903ba101237bc47d0dee096c5868a4b062246023a9c38500aa01440278a770ea60a948614753809e01441c28a770af21d4a3aad02906fe290a3a9c055009e0a9486646f796ee0c448c342b382020612152c37f10c5093e12381d503ba3e32080c17f014601d403980e9054a02a4055824f00a2014c0c1884b0dee120c02880530306212c12786f7009e45b41a382a105660c8c08046f780a6015402790c320560dfc2ef83bd02a212bc2638feb21aa127c34591d08567014c028818310961d4c192836f0642202481a805100a6060c11983470dee2a7c0a88233068e1bdc1c2805300aa0144038804f15da06c4159816d0f1e1e5c3ac8755105221e453285fb238620442004a658dc615ac383868b175d1d4e028805500a6060c42583470ea6101c27b84fb153e22c40a88a64953f2e2c54f8a6094cb0e1402a807115da299485384011fd2076483891c18512476a532c1b100a2013c1bf83ed23820ef41268a64a3830dfc038804f036207a41de84c3098e12f47f98e5323230ac472f516d8ee636c27f9c3090a3a14fc29d8f9d852616ec3298682970b0664010424f80a20154029818310960e141508071009e093c7ce832303e2089c2418b849f3b060c53191c1172d093e028805500a6060c4258347070a0a84038804f049e0c8c0f8822702022e16861837f0bbe45b41dc4101870a014c02a805100e2013c2428101116340a47b7902507da095c8168757206104060808427838a174c2ef84008203468c3108627020206c437491f51c9504068d1842703e2089c8c8819903620764200837f077a04cc261802102be0402127c05100aa014c0c1884b068e0e141508071009e093c7278f99218640ac854825706fe177c1de83b9038a130c263840521aa1c5c2fd86d31779093e02a805300a2060c1278752901314cc2938bb08def15542a386f68ea722c40b687950ea620242aa845e9163472c53442b3809e22c452e8ff3219a42cc24f83bd058e12bc8e8424f809e015402980510306212c159848503ee03647cb8f9307da093c7cd87571f390ace028805310960acc5764751970a1e3a159c4fb09ee0d1c029805500a2013c0d88a6b02da1e3c3c987950eb21d443a988290f8220242b58bb3056611948f2c63704b1212e12e884b04be2bac8e0c16d0a4e152c53c516da3e6101258ac45f161f47a43ca4a9f82da29e68f2878e8ddf1b843774a778d2611f48fd4a75a2da2022159c34705421dcc06c801b003a07dc12b82b30abe0ef40a7902885671b9c38a871706de1a1c184826b056529967cd84c714bf0ac47cf47578daa102a3a7c6090c850ac636785c3237d0a96074807300ea014c02a805100e2013c15882a506760ce4198833d065e0a84051874f153e292453980a914be07c412d918f0eae48045438151030a02ac550847d07223fac0868aa2949b091c7b9474f81521d3c5f1856310071b9c0e385d90bba1c5a3a7c74f23fe47f41be8803148740a4431c5df0771200e0ba8139076e3e5a3a7c0a3162a158c055818110061d3a42ac5dd0389200e1be856302b621540f8825b161a2c4458783951006472c0ba812f080e0284010485586fa056c5bb8b7d16f20e5440191cb02ea04bc203802103ee02823a7c80302ea3ec41bf874e9007056c123817c8e9f05d409c878b1f610a96054833b06720cf4197817f054a2a1452d8a75148a0c8c0c18261015629f43ab837314ee1c841c88a8109c629e2152c0a902fe028c055833b10960cc419e832f0eae200c373874f064607c48d185b5054a29348c783730e3a1c84403d1ed0c550a962da837d065e18842188e4d21860c242ef859b2152195c15290d48e9f060c19d884b065e0b745318a6914c2290c1c98391072a48045328151100e0c841b985470e9d201e52e81ab021a07a41f98fea8e9f149c38e856b14de20ac3a7886322e9200e0c1884b05ce0b744038a711576200c19191a30c2e21548e04757a16a0dfc3ab51fda3fe48040ba91fca40340ac1f39028a3ff3e540ba9026a3fb3e641f38f968eaf42d481390a50bbe0a941de84c7217d0ac619d8339066203a4039807500a2013c1c28757056202a405180ab03022a7c5248a7314be2a8423e825b0d2647ee7cc840f01b147e60f8825b04b10ac63ab82b1066203a402a8051239632c25c2c87110512c565c2825b162947de089811900411d5e0c18756a3eb0dfc2cd51ed8b2a19f28f3c1f104b11d5e027805100aa01cc07482b101520cec19c80a3015605fc3ab91cb14f91d5e19d833906620cf419782e705ba0a8442588030dce472c55a88c914a629a419181f123461bdc8c787210eae38fc85490a70bbe109c1de855f0201478629d84ac9007212c4038a711576151c293832308be468c401861723821d6443086f4a397151c293845f23ca200a8d0c37f0779215627d84f705ce0b748f0410183e2468c18484350a3a1964080827e9097097412f8a42901b)) (q (ReplayFast.packedGroup 6 0x1440a8804f0eb23d945c5424f8bbe0dfc027824f07791a6e2d480090002127c144838d0d360b5a127c4c7076e10d42ef804f14ca093c09f87668f1f1b4c3678fa8849f01cc03a8051027e013c12781c48e2f1b9c38b424f82a2093a21ac247153d0ede028804f086a36cc6d8878f076e3e523c7c051086a177c03a837f009e29941de8f9b095e131c7cf86cf02a2109c7b044358bbe0dfc080807300ea01440278175153e20248b68759077a095c1f384c3098e12f421a90bf217a391c28e8a6521721b3c2e381750f1e42927f7c2d906b606123c7c575030a0d6c2f582d9107e1d5e42687c8886b013c2ef837f077a2a7c12b8175098e130c257804f14ca01cc03a805102a21e3c2ba8757086a42bc7f790dd0da2109a3abcfed21561d5c86c4a4d906a46fa21ac435056220d620a8482886b42c44088ff082030a84074807300ea014c02a8051009e001c0008101086a20d48258f75208640a412381c7037e161c2c785bf0bba174c0ea9053209a407481c85a30da217a441d873f0f3a06440ff8203218e413a41ac2a100a6014402788352056218c3b34835854218f60298051009e177c3b38835149a409a21ac2a101d201cc03a805500a2013c21a863d1f72430c12381c7037e17642e981d502a2446488b908f21de461c80351f386fa012c0104dc986fa0fcc2d78dc9074e4746245851c9f7b0a4c14c83088c7b10d408082a100e601d402a8051009e001c000863d038e06fc2c3858f0b7e17742e98a9f1f623e5c7e08fbb03aa3e247d285a30da217a441d873f0f3a06440ff82031f7a431e218862e8c7b10d4080805500a2431c7d88f970466014402a82490c7a3efa8c8c07300ea0154028804b00923e248c38f668c7b0a84039807500aa014402781511ece3e948e081c50b0e163c2ee85d31f823eec369863d1f7a10c4317821923214706039807500aa01440ee81d51f7646467c4918785122c32863c24704ae093411990c6a303043c3ba87c6a1a710c430a4b0d800e00042e086d50b462c32863c055086a429c0a88fe9020242d41be90c91c9605d4150807300ea028c02780d91012003c00d814f21a60fcc2d785d3074a0e9c0e2843103b2431c30a90710456166c14482030cca2d62869c055214e392c72490c50daa434c85d856f098a432c31e90c70862120a85dd0bb0a39434e1be84bf0916432c31e90c70b6a10c41d450bb8aea10bc24144358542013c21a8766876f0f9c1bf8759076e161c2c784c3097a372428e84250826003c1d24dc98aea10bc23f4b8b87ce3eca21ac2a1009e177c0e2810101d201cc03a805100e2001c0008151086a37247cc8f691f4e09240ee81d51f8e3f147c586d50b822e2a6e4c04f0bbe091c85b8dc9219e3f3e1f487588e83001400087408eeb217c3ba4dc9848e095c86990a902ea0a8402785df038a08cc2f081e90b7a012c6e44fb7864206126e4c6d51c9a393c1bf804f077a202426184c7097a435428e863d21a210e425283a8886b0a8402785df038a0404039807500a210d412381dd1b9220d47d94dc98542013c2ef81c500ea01cc080843503aa091c124815100a23d926e3cdc91b8e14727b2c37f009e001c0008759077a0f9c2638f651f6a3e8c7c38fb70b8e1b545c5c5a305122c362f4819310933dac41d4435809e177c02884351f2a20d61f387588fdb16f402583a4886b013c2ef823306fe01440ba825722da29944048759077a0f9c26184c7097a391c85290bd217242fc28e86d50aea18f485d8435090518f62e38009000e167c30385e910721cec41a88490b0a1a4431e46f7904e1fb2080c101054201cc03a805300aa013c37b8b0d2052071c0df85dd0bb2174c0ea905320a2413480e8b8b20712c36150810116193eb603881588def05445868a9f0ded109e24f84268e83043c3a084ee9ed7217c3ce4b8b8da2102a37bc07300ea0154028804f1ece3e940e3849f0bb2174c7df86f71f752c360278766953f05d406e4a778c9e1b1a532c3ed14bf17443ac4a4b81f60c223d1c49f0dee4092205c5c10b42001c000840b0bd202b442181910e9b1d343d140a182be0282408c49f0ded1d4e122823f06111bde00480010b42170436a881082030a8437b875302020604241475381d201d402a805105661d4c52582471f71292e02782a494871684408c5e9237a0e323a9c38500e2013c3a984048eaf127c369842781564742159c38500a60154038804f00120004861902b06fe05442ef8feb21521d641de81c5093e101425784c703b2435483986d30b5213bc8e6838c82031bdc08082b300a2014c2418579048e3e02159c1010dee05442408385054201c402782b30ea61002159c385054201c402783ed1022091c2638385054201cc03a805100e2013c213824f81560924159824f1f5247047b542b385623f3c3ab8fac82031bdc039807500a60154028804f020211fc3aa85790aea15bc0a890cd009e0dfc1db87590ba21e3a080c10100a60acc0c285792069212e42688168f17194c13f42b380aa054415985790aea15bc866807300ea0144027837f07da1e2c3c7c4af098e12f4055804f22da1e3c8c8851d14be202604e80d88f1f3fb485590d9093e1b4c8e846f7870a0a84074805300aa0144038804f0dee20243c7886302ea04e44258fb911630dfc1db4863848e3dda3c7c78f2055) (q (ReplayFast.packedGroup 6 0x75480e87c920710026122810101d201cc03a805300a201c4027837f001240ac7bb88630bbe1d9c6e481c320ae075480f903b0daa0ac406f80db077a003c00d8f7702f605e482c840b02b1109e3a487788563415c2e085a32076001c0008744801309140298051009e177c00482b1084e18f43b38dc90951109e532879720590ac600485df06fe0914039807500a6014402784270c7a1d9c6e4869b1efa3de432483bd0eb2191c35e83e70c123dfc7b98f7b083e0ac234dc427048a0024027805100a618f406d809d0136006c00780df02f605e42ef875907ce0dfc1de8773038607543b3807300ea01c40ac87c50d7a1924708902310a2411a31ec24704923df2213c0090bbe0dfc122805300aa01440278f6f0eaa40c41de83e704ae409c3b3824500a601d425784271fa201447b7804f04ae036c00d800f01be05ec0bc840b8f8a1af432440098bbe0914029804f001218f43b38dc9081612a6366837f077a1a6c81e86d320c212a4831469b8d9a1b54367903f208212a61b885790d7a1cd2205c009009e177c31e81c303aa3724122810100e601d40298051000e00042058f791eda3dc42e087c88817002402785df0c7a070c0ea8dc9048a01cc03a80530eb20f9c2549037207a102c80c44a9809e18f406d809d0136006c00780df02f605e42ef875907ce0dfc1de87730012070c0ea8dc90ece0914080807300ea014c25490211c16411434d8fd510a3006c007804f0bbe0dfc1de81810f8a0adc25d83090a3a214429d848290a3006c007811f05020ca48ed84150a8112a6122807300ea014c038818102b21f1425d88512036380c28e8b0d050212a408f48518b8229323e2c2c1099a09cc245811e8c7b0024122805300a2013c123863d0d9a21440d687c507da180a428c5df038a07743e2cf790daa3dc231ec009048e18f40d682450bbe01cc03a805300a201c40278a650eb23de41f381591ee6102c7b687a3808e16ec14e81a88c7b00242ef824500e601d40298051009e18f40e281dd03aa3de42058f6c8013177c1bf824500a60154028804f1ede1d5453283bd07ce40b425790270f8a036c007801b0f2e0914029807500e640b43d18fd10b8200242058499202e0a7408f47c5848a014c0288f6f00e601d412682530f2e17046fd8df9237e102c213841f202e3f448178047053a16cc0d481ab035a088c184824f81f61e2a122c0e900aa0144027824f048a3ee486181750f89204625084a50a3913162b28184848b093c02a8051009e13147cb82451f7e09242ec8dc9038e070c7dd82bf1f4a3f042e186d110a11f1e2e981c4848b0914127805500a213147b482bf1f4a1b4c7e04245849e015402884c51f2e013c1228dc91f76170442881c3037e161c15d82b51f4a01540288dbf1b7a01cc03a81511ece20443e391871f620c247c491910412069a428c05500a2013c7cb8dc91f7604040398075000e00040ea8f891f4a1f262d187458bd220ec41f873f0e8a1e743e4819105b207fc1ad8264848b01541278051098a36fc6de8f97020209147b482b5035a3e943a9836d00aa01446df8dbd00e601d40a88f670f8e3eec1349185042a3e2434d828910a23ec23e3c07300ea01540288811230e3ec47c491910b7a1f1a7b4c24f00aa01442628f97020201cc02a805102a23d9c7d291c11611131602781750f8a13126e4c5d303ba070a41ac2bf14ed131602a824f098a392c724804f02ea1cec54f80d904a6006c0a782b5061220d40c28579219921461f98afc906b0dbc86644c5809e05d43e284c50d9a093c039807500aa013c0a8813f1fd2429c36a90c5219a174c2bc85ad038a17f40ec83f320e242d4144883523b513160278175098a1f1612380de8e77026c12680d6898b12bc127810100e601d402a81511fd2109c85a8a9f04a6093412b80551c9639240ba804f01b2202400784c507e637242b78484898b015486490a71fd2392c72490c5230e41c42de84c5034e06a4149917e898b16f486490c50b82429c7258e49095e06c47b490bb0ade13148658fef0f8a1f2439d874510a220fc7e3c69f0afe17a27b4c37d0922122c2cd90d307513d962d685fe9487006c06c4009801200045214f6184f60c225c5c53b08891f2e53c816e876f0c4c1b1424f849e177c1db47c7842a069a37dc6fb21ee1b3c87e46fb8daa1b4c89342b39ed61f1a127c2b3049e177c074807300ea01440278767038a091c12481dd03aa3e9c7e38fc51f1605448c38f688567177c1db824f01d20acc85b80511f32177c080807300ea01c40278767038a095c12682531f9e07a40ba837f077a202425784c3098e12f437d47c38e8a205c27746fb9c9e393428e871721ae15dc85490cf0daa1f0c17787cb0df61cca3e5c04b0b7a0d6c16c8ff30f960ea43a48499103213ba3e1d0a9219e1b547268e4f0612320436f86fb06de15dc39942b381d201441278f99153e03a4028824f1f3205d47268e4f0bbe0404039807500e2093412982b3057e06b415a90a921aa0c241c2837f009e054409f8feb0776127c36984050d3641cc2d88b8b050206941118323030a43442b2841f0f852e2e002800123020b5a159c24f01d201d4159424f849e177c0278767076f0dfc02783b6849f013c12785df086b0dfc1dbc13f0779093e1db85df009e07140ea81dd0492093c21a807300ea) (ReplayFast.packedGroup 6 0x41cc2599205244e2f923c0c6d1054e1e047e3c5c31f8d0e361ba838ca40b08cc84a85c506ee3be402a83af0fe221743ad807d00f6000c9039205243a05ac0649270a5430ca4184529f81c601e2919c06b057e415a913c247049248ca90ed073212a4874913523d8b6648f27e3c84310b23f1a3c0c7d50ec61e04904529d804e01ea90cd21900f54a6e03491a0a53318243858642a52f01bc40652958b5e180292ac4c124a90ee61bf83b8a5270dfc03684c707750ee61df83b8877b15241de529183ce1802422c85f10894a3e0f3808ca51b16bc945c1df0c011da642e8768a513006c07047cd90e21f3417552878efe21343af52458ba24912942c0f72507127c01a810e8487090c18452818c9e1b0293fc5950c8d480e25b82a724051a7e1ba869e90af0dfc2e883f107711a7e24f803509de205440c885f104e1f9c42b838d0afe1a7a93ec323044d49ee3c087d5103549e635884cea4ef0df41d352758b12191a939c5130a1a1322938d0c71f1549be25983aea4db00d424f80f7071a04ac3f2926b90ba1dea934c041023d495e1be804524ad499e2e985fea4cb1f9c24f885f102a13ca931c6070c35498607b812aa4bf091c6e4525d8b26008292dc175205d49663f3885f0eba01ea92bc43d074910ee21d842b0a3949162d79244a4ab12ec28e5253808202e2928c643249f1a842cd524d80aa172a91ac2b7057a0c2284ad2352129492e2d581c90bfd48de2e785fea46b48dc91a5249a00e01da923c09501b501fe304862e80fb01f4000807ea48b0fa42fe524386ea00ac1c652418c12191a91fc5cd0c8d485690a862aa47b193c37c867aa47746543c8523983f20c22803d0070fcd48de36e909ca46b16b49189072a467426422d8f8aa463174c917c1dd0bfd172e1bb85cb09620eba916c2491b9148ae0248158a44f489c0308ef8a44f489c914c1d12105489e1f2806f244e423c2e28377009e01ec3b187d50ff20ebc03584b3203d489e84780271fbe17141bb804f21061b5488c883910ba1fc41d784b302a2407a912c07b0ec61f5442185e6a447086c1058308a443143421f521f8baa1c2c326904ea43b003400a859f212e168410f9089087a02ea90dc59f0bd119362ca864ca433009c0a88fdea42f18b490ac5950cf5484e361863f0b353f561bf83eb1fa913461408680899f133c28584d0854b01bc152521189161332907c64f0b72166a906c1571fbd482e24f838ca4074804901812a8c970df4325520980a604ac001807aa40f00a40128f3aa40b0ddc1d78129240747043fa52018b9612dc1d751ffa23201548fec84100f647ee4138760a3eb176c03183baa17f00e485f4f71830e3dc28edc67b04ee18d21dac37f07694706426877ea37f01a41dc5191a2b205c23c2c06f0f09461e09c8561099946061f985af0bf9308e8c08c23063a2d5a8c0c313061a0c3c5b2516d8a0e14041a887128d0b1aac03a41a38086068a33fc0cb019a291231ac6850b1619fa318c6350b1218c28b5c2f505da1c6c38a512788fa14dc22448698dc214bc05687c90c32081c43487ab909e1eaa88cc5c50bd143f636b909c835716f40d544a38946147287bc095016d43be327867ca1bb193c2dc867ca1b308ec371916aa1a716d48dc4191830e00bc1018190a193193c82750c7812a035a85fc095017542ee37386e50e61416628783088d93193c34046c58d8a16443644fc185d63f0443050578bba071a3aac3470ea9414e06d81f3012a08ba828c37d0a6a14dc1d447d385d61f8c3e947c190b61f02827c5d50e161b0a821c229046207cc05c503d8d861b0415f84caa077025405c503182be02e2817c09501b1408e0f98020a03709cc18450198bb2166a7b3c05d1ecd1e7603c879d200f217c3ae4ff380f23fc63f8885d0eb53fbe00b8a4287930f8c1e48d669fab00fc1d34fcf8b9a17fa7e0c8710f993efe0c391d903293e96199835e87170dd41c54f7f90ba1fc27bec5090a3611027bdc18703211bc637083190de13de62e685fc9ee71ba47b94f7786ea16841ea838a9eeb191c0f88308841b08341844f738ca214727b8c2890b4600cc0c94f698b420f642f44f6783e2026c06b4e118812148c2104b0d827215840be40c18ac60d5c38a40bd817a003c0604a4d8a760e4422048638dce157c35e871290a30cfc0678172876f0ccc1db48358ce619842cd47c9863a186437a47c5862614942a287978ad60d8c3bcc82f10621f7a380c6e70696156c39187130baa0c9429c87010c121cf23a4c55b0e911d560f8825d04b11d2637387230e8b0d2c38a473f8a7e1c0239ec6e50e02193c2d9859a8d37006c00b856101b118f63ae84a980161cfc39e440b8c1e104a122c06d04890ef62b58709056321bc414424586fe131c2ed83bc82f7131c41a410186aa1c5a039c5b103b21802004c5a30321001e029805500a2013c12280091eea40a41238dc9209a01cc82886492072001c3688100800f0914029800900aa013c81480511eea091c6e4904d00e641442ec81c30c92001c2e18101a0a61c2c82a4073848a014c0048055009e40a40288f75048e372482680730daa40e2039c24500a6002402a804f205201447ba82471b9241342e0800700e6415203ac3510e2101ce1b88266800f0914029800900aa013c81480511eea091c6e4904d020201cc03a80070002)))) (q (q (ReplayFast.packedGroup 6 0x3ce47ee83750062024420d80f7093e0e243f28739126624dc49dc53b109f12b428984408b0708c404982a302aa48241dd805702ae114484390911e723f7484083750062466c2d086d5012203dc3f286990e7220ec2c185e28acf076c030916a8777114480e42a3a1fa018c1dd91f48127055491e8f25207a08c40498f8d0b5e48647c49185109e3e0a049cf6d1b5a00fc9048f8906ee016c25985c512760ebc3f987f52382212c92685670ad2055c7af8f8501ee00b493086d5025212a415184ef012605cc24d879909fd493627584990c9548f691e92190462424c2e6928ca47b055c904903d007e05541188451203a424479c90811fba015c07280910daa03dc0168061111e22340468739039220e42f6c5ed0afa17aa917c8390bc548a6255864aa413018c458503d846240f49049219078e3e2290cc063077548269048063010240f42d792190b9a180290cd09304614826904903d077608c41e39070a42f1b1c360834f2427158c0be509388a2114c8495209a07a00fc947503d84624824031903ca41f103c050520d9c4e38a428e520ba382002a904c231116240f2903c6990711480e20d838aa40316ac30051ff8e721f928fed1bd236947d61ef83d3211546fe8da85a1006a20ec34c838ca37745740b851b58b42179a8cdc41b1eed4616228844f1f1d45ae12491478bb2070a87ec3d3078e421a841c777001540f61ef83c721210eee2e883ba9c57462c90c4e118baa484a438c5dd2079037e03280de90d30f448ff48658636451a42fc31d10d121761be908290b7019c7e3484f8b9a4a4241bc5ab245d20c61be920e8f930ddc9004009830e00223a4c6e10f911c063808748905f11ac7084195830e06520c9c18703250e261ba8388871f0dd41c748278586466a1d7c377075d1c1637187048e0f1b8c383482584b646d2411c6e123751bce37086f28deb1b8437a47098dc61c22410c3d91c551f8e36b923c8f331f8c3cc478d8fc61e323e8c8310fa11f56418882e8e971f543a547638faa1d8a3a3c8270e8d206641388188fef209c3fb47ff909e1ffa3b7c84f0edd1ee642d87b88f9f21943e7474390ca1d0a3fec8650ff92076438881c8f7b21c43de476590be1d9239cc85d0e71161641b858489ff209427f481f904213fa40ec81d09fd1f4641184fe8f9f207c27f42eb8fa20baa3a1c7cf05d5002e3a1800a8e731ce400547478e8e002a3a5c74b0015427637c85b3242d426e1bf91f4a1330f3c92645a786fe46fa0c8c5a70321425e2ad916a961b056c586440b8702102a39fc6e50e7d21462aa88509ee307347b847458dce1d12039c5d300e51cee033873a82070574081470f8dce1c3a389c6e70e251c56373871488270e0420943a386fa0e8a1d4c37d07511856375861487770dfc1dd44978706125a0bec15b02f9425618f9174874b0df41d243a186fa0e823c0c06b0f01423e2ed9292a113019c92f486386a2218a060c6e701811d9e03787668fdb0df43f6508388660e92839c0210b26070a80fc2570c91129e24584c88463129c0aa823081bf037c09b81be9fbf04bc0104fc783b6023240bc3d9102d3e2e39a8f3b8cd21cca3f3c295061108c680f823100b6423c25380571f16177c83983a780c2076c12381c28463129c03083a70fce177c1dc422b84560bc41184ef987d61d622bfc3d90afd1f9e25383a700c6177c3ac9073074e129c84183eb211242542d083a70bbe129c03181db0386092484c85c10daa178c41d885f0fce38ac9064e2d80c61d62715c0350afd21662eb875890ab16d492b484d869a46121d3c4a702ae0e9a3f8c40f08891dfe00780da8ef7157c08043a7a11e425484186d5079a3f7c2e28377094e018442a901f01ee12cc3bd83af21361fc43fa85dd10ba2134409877f09de498424c849f054242240e285b906fa00fc04583a690ab055425348438c12166a40bc0351ed246f42bf4781857e21523bdc3772405129e84a8ef92452129a3b0d27b0255129e77c909507ca129a37fc06f0eb115fe1ba85a124151306015807a894f129c25790731df2425484186d5240e1304027805300a2407c7c585df098e091c84d81c70542052c7e387d50ec601f400390c71e7513062bf81512106481c03784a7212a420c36a92071df2407c3c0909b0bb612ec260857f06fe41cc7168e2b0ec21dec2e090990492071c35886bd0c8a184430792350a3a42741b686ff0e5d1dee84a91fd21fa42223b0d207212a3be480f87812136176c36a84a7095e41cc41c883f1082217442688270ef6205c3b084f100f648242b2800305421e140e3812904be1a760b581848aff420c9038ef9212a1b5425384af20e63f7c94e87630faa206c421885909e215940ac84c7098601b484d85c31f8e17a490d82a10afe425c3c285df038e1a7412f8101213a1be439952079df2425436a84a7095e1784847840306ee171402a83af23fa1fdc3f89089104e2174420875b0bd2486c03d859d212e495c9035227a32e0d7290ec37724dd47f601591fd1ed11a761248609038e191415087030d3948667b9851d01fe125a902c21f04d11e0625a8780894f4a5c90244a3894e128a87ec049212a17a490d859d212e193c255920f0752187487e867aa40b3be484190950daa423c02a9205203e486484a85c50ec61f5442185eaa40b423c84a85e10806) (q (ReplayFast.packedGroup 6 0x98a2f5c02500a24a7a22cc45923f62104895913725b244cc2e092c924ae17aa22cd12b08b23d6c964812d1e42496496ac00700f94966895812d1e4211647ad8025259201ea923c04b24ed48963ad8f7f243946f68de838aa2574b64899812d07ca3c8222cd2d9226604b479083e521b604b4790845900a23f34027885d848e491a22cd2d92266217485185a308b244dc2e092c9025a4894790485da1b6010c96a445988b2448c0968f210056444c01490a30b7a2174895913708a63f3404a806901b6405612390da90bb0f9c42e445988b2011402180412226428c80a92c9025a3c8402a925923f64a7292cd2d92266168496487a1258e440a22cd13708b2496296ac21703aa16ec0d3525988b63f3276ac5a125e111660968f2108b200a485190f7042e436a22cc09508b2444c96a912b086602e222cc12d1e420154964925925b244cc2d0812d1e42015405191370b824b2476a807b0eb63dfc1d7845508b2113c97852d9a5b2436a979c5af07e62172914c04924512176022885ca5e30e341c585290912108c977c7ff103d482e0ec920aa5a316bc96852ed895e4682975c5ad0dba17f2974c06d14bd4b9e2d4838aa5a7174496952e58b5e174c97052e38ec601ea901c5a924054b861f98600a5bf103430a52dd84e60b0296cd2d903ba44dc2e990891f9a116c89183ed25b716b430042b385660b5a96cd12b226e42242298fcca5af16bc88952d5889e44da969c3ed0b4d4b269649136a59f174430052cb80d6482a964c12d1e424b2489192cf1f9a4b2c037845314ca44aa968c3e907494b3e03481c921b6091c966c5df03854b260968f2108b63f3496492cba266074488152c9a112436a7f8cff100ed4b1e01a828903254b162dd81a8a58700dc1e1819310924462960c273069a0b0295fc50109994af62c38758a5770c9c8d152b98266040a95bc1e5007a018490552b58b62069a959c0370b524ac414487ef0e9a064a958c49f071904b609690daa4db12cc1e383aea417174c2d887f3838a070c0d4884d034d1dde2de81a8825b04b47e68157202a01840ed8777077e49b4956808d222600f401c90a31eb6061c04883c122461e14458813f20ca440c02b82890fe51dde2b39137025a3f349058776a55b00fc1fa808ca55716f40d3520b8ace44dc0ed806102ae40549058f5b007202341f583f1222644cc2e085a110421a6441d92570bc5482e0ed8785054201840ab9015025a3f34048802d24da0fbc458808d095e00fc01e813f2226428c8328375030e015c07b920b025549b62b39137025a3f34229912aa17f085c0d3485780c6215a7c4d21d09661f0e3e187f48fe700d41ba80f721064a123bbc45b2245112603183f1011904b6881812d0392017476b8ed30892428c01e83a7048e161c0df81a7035209cc10a820906120d3c06e4449839a3e22096c1db00ba055c80a812d2266179c8898035089200f485185a922060a240c9879f0eee4a14955444980ba02341df84488bcf00fc1fb808c825b440c0aa92b302ae405436a88172226017401f808d07d6448c1bb83bf0bce3d6c0169065099e03dc90e805b09661fcc3fa88df09524704123808f025911262248f89a11244ca224d2b30bce3e24224912a9f133e24891805d07de3f1a7c4c5c524d9179e0ed92ad012a00e402e808d077e4ac485185a3217e444c1be83eb224617142f388391efe487483282471f1206fa85fd2b12146017401c808d077e4ab485f92b38b7e0e9a958c039042e069c2c383a6a55b025401c92ad21464abe10b80b6a55b073488150bf806e168c2f3883b0d323dac1c58f7b082a07fc85f526da4da3dfc90e92ab82aa4192936c5a11072446492bc6d5220547f62bc84848a0b436c125924688933e1c7ad4443888614142245147806a495a849ca2d146213545124f9184ae17640e34f8f84ae451a7c4c0210282035a096c1bf01ae0a840b5812c9f0f47f47924f6d90761a642368f76812701848498093101a3e227afc3710309024e8498093077e022c7c38f8f0b9205547b6805b096648743fa91c100c2055c7af8f8524c20a8415381c50bba3e427c3c08b06ee01841df85d9038a0a840ab81551ebe3db402d84b324c247043fa921d0afa17149368f8d07ee3e1a90ec05b24394aa632d859a8d3f1b4c34f52a78f560baa952c4b32547055480b524d84e60a7a849d24d21254a362ee81c2a127424c9469070a52707e42cd509380c208c40ed916b101a424a947c4ab07514a36030880ca4f7184404b81fca4e346f42f1526f8b9a49962d585fea4bf10647bb5257893e0e22926c451046148f62d691f58b9e1b642ff51bf86a20c228cdc84b0fe943f62e584b121f946162cf85e2a1fb1fd442584f0a10f175c8d05081903a1e0a81ed2651041407629a84ac9fbb14dc21f4f39822a040a792c031233536b625a907a926700fc151c5af0749024e0498039126e482415180930072055403089331eda3e347c485c50966016c1d78f7f107202347c281c9199b1b542f6493380c248240498039046202340ed89329987127c8df42a3846240f4151493783be0184046493388a241c22c1c5cf0db24a021ddc2790205024e049815504620a8c1dd8f251f0e3db420d92091f1212cc66181571ebe127c49d8ccc877708c404982a302aa160c90c81570776015c1188451210e) (ReplayFast.packedGroup 6 0x80c70d803d008e35646e984ad07b64bdc24f87ef19821d8c05492d500ee072402a80531c9237e440683b1027e07129cdd3a31ca12b9e284851b070a111c6c58e55083e4e541798305045a2b9c0238dd3070a142428b939a95cf142428d8385088e362c72a841f272a008c1798305045a4e7c6ac8e1b083e169471f81cb03222b9c3d081e90dee0e2c1df83c52747297c724539f9c3600ec6e9939f051238fa9cfc2f306024e7a9d0c3bf00f94e7e14f8b5aa73712b424f8b929c771b7471d5399a732012c01f8d54a733358401e8e22a72b0bcc182822d0a360574284815f1caa362c9cc93952736111a9cec0cf1b614e5670d820302ba057c9ca841f1c8a4e6e1be8020a733362c72a82f3060a08b428d815d0a12057c8f98021088e391420f88ef0152225a9cbc33506c14e560ae815f11de00823e1c4b10f86172a9c9c5df00de4b5a9c8c0af02cd4e3e08d8158a71b13842718a10a717288c9c4c4e3146d4e1e1c1837f09954e162b086b1029613323edc33105560d843e087daa7071bac9c0c60f0a3905260a1814900414dfe2a486e30a4e1f3a9bec48b09594dee0fb8258a6f30df41c0843ea6ef198c33a859aa1b307b406690d8a6eb16442c38680a6e710141fe85d1234143661a0863b21b14dc62939366a2730cf489c536f88e6151c9b6c52726ce4dae8f5856aa6d3144c28684cca6cf0c6c0548166a6cb0d241ab8734a6c712142215361a21a3c6c1e29116a6bf0f5c1ea8f1ea6bb443c78983e322214d6e3058412a6b3476c14f535786aa4d5635493538abe1c4a99fc6bd267d30a69a98c29059630529a9c2d1058631829a8c55b0e3e4d3e1aa871486bf0d7c9a6d14f0e0d4d2e3d68234a69317740e053478a4a208a42fc1ed10bd4d162498102a6870c948a9534180ce06fa99fc13f05814cf61a185570e114cee3dc828aa673157c3a253378df242b299ac5b7034d19362c8864ca3cb030c8f247b38f6608ea999c6ab0e251ece8ab87b2a66309b4163828aa273152489c4749867a1c1a3a3c52f0e91108e20484228b0b1d1c2c2532f866e4c5e2a79316a65b0cdc383531b8a720cac2ad871b06a2454c38987150c3e4c6a995c1eb24694ca62e985fca64f45ec37953258b6a49da991c51308894c863e08792a63f16e41d2531d8bb2070298dc5d50e794c662478102a62f1a243835315844e4c4e2db81a8a623185c37a530f832e4c3637c8228a617122c265530980ce0082587cb0f08c54c161a1915b0e0d4c062ed83b4a5f3028c0c68226a5b3185c11652a18c761c2253ac70914ea118a944c2f90451495e29586f2a34f469c3795219868e09628e7c6970e0d44e63458706a26709b43e64169821a05a2891c7ff0f11444e2ed8e2ca1b71a1c38350a38b760692832c227202b07d431548078b66201a790c5950c553b5e090868705811c360578a6a8a0b47a422f44d18b620692252c76f0f29128624f8035239e0e3222cc5b1007a069a1dcc3f1243108562d69300825b116409683b90b9a4b6207cc06501f104b60969015042904b61dc84590b9a191c32485950c1e18441dc812d260a17ec2fc821508b23b5c7698f9106a210d425284a10a3a1c3489c44358d0219ec13992a0825b0ee498285fb0bf20efc22c85cd25f208540968f21222600ac86d824b03c6428c2d486470b2a10d43ae86991ed60e340c9849909a110d628284590772173410a812d1e42013c029805520ca448c12b84350ecd440e07d827e9f23019c7c84f5b82ea0194944814e87730ee4851930503aa436a282d2f9025a01ec79043b9842a019c89983b9224614147ad812d1e424be41e8802922064b542d192f924ad141610a850508b10ee610a845900d20ee47ad809509df095c06d43b988b2175c10a8069077204b4790802925f213bc983c7a123f64b52277c459042a436c89985d700d20ee42d1812d1e4200a497c8193050213bc3af92d5a5aa01ea277d103042a11640348f910496175c1dc84eea60b08547c7845885d71ec417553038f5e08ea980c5cd0dba17fa97fc55b0e254bf60348858a5f7009c94e90070afd3ef6007809b1f7a06a297cc21508b207247c7c0671f1d49fe2c8927ea5ef009c1ed92b0a5eb010c0d352f18fae0d8a923c5bd248d4b669759138a5af16f402587f2a593070c42681c4a53f01141d14215842a436a92cc4c323413f362de804b0751102e04c840a89831f641b04215842a130237fc61103f9085622c82490bb249d422c82490bb207240e1800d038207240968f2108b23b5c76991030396428c0d381a9042a0824139830906a21922260c459049217647e686ff226648b40ee806f0382448c92c84c10ebe1d5c94f8fcf0d9a440c15082d906b6099a94fd27508b149660968f21077e0f1496b86008dff11642ec8fcd025a3c8492c84c1077e0f4437f9122898304b479080510bd63d6c26090a3005201ea260c12d1e42075410b8043034e16f42609112a4b3116412485d91dae3b4c92c90a303aa070c0e0800d0c92191c1a885890c22069c0d482152035496622c85d90b46440c92b912300de0ee422c8249025a3c842ec85a300521d747b581930502440c92b91230ece01bc3af84ef909611648d086470c9212bc2ca858910c61b5427784990d021c643415257a3f621040968f2107a21b5488c51378b2a1624340512b848e))) (q (ReplayFast.packedGroup 6 0xf5c761802f1d220f649718d9f07ae3b0c0178e9102121dcc6e280910b4200c41ba85090a36111c18282f3112235c40718d95111a08bc023819f1bd227640868107071a01448ff4891821200bc74885090a364b8c2238d9f060a0bcc28b803b007a12b46f4822f093e33040578b8882131dcc0178e9107ae3b0c0ae815f1b8a04241e18ea706fe0082084c02f1d224b8c0c88d9f02ba057c44880e31ae202340e481e102ae39dc71992b31bd100be0ae815f06fa00849718d9f02be05748f98e3307ae3b0c01f80491ae237a40e793d5073a1dcc6e283e500a2038c048802f030e17ac4478a0b0eba042425453d5807e35c418292e305e6057c0ae91f3045e367c1eb8ec30ee6371407183e51b294b8e1eb8ec301ae3ae49ee8e9125c6008c01c8043008235c47198de9039e15fc06b8eb927ba3a443f7874d27aa39da971d2e327c33a9c9efc37f255d4b8e1eb8ec301ae3ae49ee8e910b42057c72a93df27c2105497180b703fe085c719803725ce1fbc3a68f7b0392073c9018d70a5c74f7c06b8eb927ba3a442d080230072010c1c58d711c661fbc02a81cf25c54f869ef80d71d724f74748815f017200e402180411ae238cc6f48055039e4bea9eec04527b94f7e06b8eb907a20f0c6b88e9100724f762199030a7b70c14179815f017202f40218228a7b31dcc6e243d781ae3ae453283d71d4e35c49ec93db25e63a441e2802b0902105472a80d71d724bcc74881c903c638cc73b92e723b24f529edd3d903ba06429ecc0d71d72299475387731b8a116c76785cd25b54f562d4815f1ef64b1c0ff8de9008202da1ebc51b0a120f5c90185e7088e1202901c03901190f5e18282f302be07940f3807f045200e405b40d7a406367c1eb804506fa035c957c15d02be01bc01040d79d4e035c2288dc48f3b4f5471943d788d2142428d843f1d22035c6e292af1c66480c6cf93d3206207fc01c8d7101ce0f5c028879d27ab072c73b479d8b5200dc3ce8f7a81af057c0ad8e5527aa01a406b53d59caa056c9ea93d7849603729eacea7089e3b3a9e9c51b0a12057c05e80b7008a10fa957d2031b3e010c0af92af1ca94f460f18e54a79f074403e52038146480c6e2815f02b6019c0c880d7848e035a9e4c2472791480e9018d71014601840c88567279d480e051920300fe01bc9e85203a79e39dc012815d07c24f4c0e481d503ba17ac7198ec30eba168c34c8f6b0326480c7b882811d2237a402484ab023d4f4e1248d7f27a3114475353cf88a63b3a9e6c3bf00ed4f2e2ab8172a793057c0ad80e180ce03829e3c5330ddd4f16726844f1c91384e09386971c25366672883d11c9135fe03792cc9a9735fc6a580e301ca35a26a5cd4b01ce36626bfcd4f1afe03a46e053c38a36144428485171b82371c2278dbca73b056c0c24997a73a265a841d083021d4f0630482fb060216ac93790190d4a0b029dfc6a909914ef603f8d8b00ce36c407180611ab129ee0668a7a9d474ef41ec8ea2a77b3a141e68e8c9d470f0475148ed8b6a00fc1fa88eca7770dfc28885090a2e055c0aa84ad1bb2132c6fe8e651cd2127c9dcc4b3129d4ede0658d7ea76b04fc9d9c6b1058148fe304923e9b4705740af837d007e00826caca09015e26ca6c9c13f02b136066c98d951b46360402a849f0f8547b68f6862ca763174c0ec85ff0cd613429d7c3cf07b63a129d4c029004a361a7f9c0551fe642629d1c5d525314b5602a83ae9087182480c407f8322362c03f8e511c7e1b549d48d59004a07441f292d50eba47ec7b5884110860df41bf8e451c9217147b448438daa4e8c72285a11ed24e9c2df85c11cba16cc32788431cb14e8e0ae815f274600829d4c07f1ca238fc0c893a9275e1b540ae815f00420df41bf8e451c9216840ab81551ba637e425984a0a75f00fc01e803b1c8a386c6e981cd25654ea61ec93a9077e0f641ef93ad9c8a39349d5c5b511d94ea601f8e44a74f170c36785e8a74b16842d18e450096386a9d1c04b0092386c7b88dd2a72b05740af8599004123b621883a480ff064428d815d0a12057c03f802106fa23b422085970b56398437c862a91db362c0af815d00fe00841be8e4500620dfc724859724ba06442d5830505e60f049ca82271c3618bc2d4841507161fbc3b188ed1ab24e7c71f48ed82ba057c1fc88ed015222429cfc0552737072c03d539580e64e540ec85fea72b0dfc72483f91ab201541be8e45078200c40af815b260e01dc07180d91b6149760ae815f24b93fc67f89098a60f1d6c7bf90990db23972573cdb108b6396203fc07f039206442e985ab0bfe1b7473049a180aa0f6c3ad8f7f0b96193c72e407f80fe39145738d5907b6008c0c88d8b060a0bcc4d08047044e386c2d492d50eba1a641c584150c621be473049a180fe39145738d5907b6008c6c585090a2e374c02684ad093e4b543ae8699228e076405589a09643116c6d84ae7832216ac57383f90ba64a2a573c07f1c8a00ec6e9849f0a2e14242568d8b1c9a3df420d81df164101fe0c8830505e6012c113807f0ba62b9a03fc5ab072a0fcc1f48e4d1c92113c03f8e5895cf4bac7304191a72a39546c58ae71c8a00fc6ac8191077e0f3c1f2939a832300fc6ac804b1c36008c97b930703214bde0e58e3e95cf362c72a93950046146c2848517070a169420f844715ce) (q (ReplayFast.packedGroup 6 0x1f40238043113a008c6b884151efa0fb436c8d811aba36d46e58dbd1b7236a42e384b10d3d357602880e308b601dc6ef8e850eba127c9034d4f8b5607242e985ff2792241c6a78d5d00de1e1435891a09abb146c28885090a2e35726a7c5ab0392174c2ff8e3b0a2207242e985171a9e01bc3c291a1027e13326a7c90703964f246a7421f843e109c05e8045086e0ff26a8c9070ba6072415081c104920714006807d1aa2144428b87852792146c2848d5d9a9e072c6d5845b2419354671a81cb1cf5353e734845b1b69241e2d581c90ba617fc09186dd1af52276025807c8f3b1e74017480d843e10dc05e479d8246203444e879d120d22766ae889d1ad9203609181c9031a01f410c804700860034011804b22d644ac6ca93991a9e35746a88d751ada168436a83d9094212bc22d880d1ac936566ca80511b8636747468de507b6038c03b87630fde451c20a8d9f0c61370e02883e503a237646c78e651042038c9244d9f8df23b2c0e88e809b2b370c0e88db49ae308642db93b10c61109e0af84269aab17641249240920f39cc0e78e1e8f3b07443ce489d839a07446aa479d9ada072c717457f8ba64802213c21f016d06462db8225034d048e0aa81570322109c0ae85110a2e057c2bf879d07f20fdc1f884cb00c20084483889d0a2e142425681c91b9e380424f8df905e60c0409149078a2e142425681c905e60c046ef8e85093e3924091c1231ae20a7c1448906913b145c28484ad02be0574030802102b612cc4a7889d118e36542b3908901964f0a6cacdd3093e39126b8c1232112024a3cec427126d15fe49b8dd91bfa057428885090a2e057c1fb83f1095a39942658e69093e12cc4a780830041109e0e485ab0ba6021c3004191832200e401e803f00460724213879d1bfa3764006803900fe159c73d85c1007e3994011857f07b21f947bf926b243a39a49668785101a091c15084af1b6a224602b92608f3b003401e8071039a37d46e893990b421b541ec84a1095e12cc4068e26884f0bcc180829f1c1237947398e2f1b3a03dc1448e8d0b5237942848517095a4a0c24f842713ba1e840548194832307240ae82f30a120c0428b815f032237947398e5102460a7c717828900c2368c0108e8d095a127c4834191839206440ae815f00c2368c010807f06fe04b42f5c3fb011906460e4815d02be048c0c881cd00c2368c9dd80208323146c0ae85110a12145c0af8df51ba201846d18021095a388c1bf9387093e4ee4906412d886e40c2091c03d00f904262d9862e81af1754323407d84324cd2017c0d71d7200bc03e8e33025a35c41fc8ec30212073473b4109805e035c75c812d1ae20fbc75383f91d86048c748807d1c6616a41df81910d3220ec0849118832300bc06b8eb9025a35c41f78ea707f23b0c0918e9100fa38cc2d48037077e05741c692b1093237a401d811f050239dc36a92c2825b04b475381231d2201f47198037005e0efc28885170322383426585eb273e39da2f5c02f00e204b409184011d4e3a4403e8e330b5200dc1df82f30a121d743ad86991efe0e3484c921d09323b4c2e485ad0c9e1b642c18ecf0cf61c2c8a94191832201f43ce4191825a3a9c02a81231d2201f471985a9006e00bc1df81511bd24ac4803929c825b048c748807d1c6600dc01783bf01ae3ae41f68ec3039e04b403d81911bd201f471980d71d7200bc1f68ec3039e048c74885a9006e0efc0ae875d0d323dac1c6838b0326002424c828124d202bc6cf419180fa38cc06b8eb9005e0fb476181cf02463a441df92fb025b013c02893d880fb048c748802f077e035c75c85eb001a008c021803d008e06446b88de9025a3a9c1f68ec3104222443f7876300ee01f402881c9259a091c6e248918bd600f46b8800d008622446cf412d8bd600f46b88055001a010c6cf8023005e0efc09680771123038c9ec412d8bd600340218191005e00f41d581230802078c2d88e91008e37a424f8d7100aa0efc3ad8f7f21323b4c09692368bd717ac761889127a21e8a448c5eb1d864f4401783bf0bd63b0c06b8eb907da3a9c1fc8d7100aa37a40918e91093e04b42d88e77111a48dc769488d8da61f0a096c6cd0db21f0c09645eb805e035c75c85eb1ae20fbc75385c502463a442d083bf1cee1b544468de9102e12840e484b109663b4c3c08e0c911b022c3d145eba7c2048c03885e1005e0f5e1d584008247035c75c812327ba367a091c0d71d7200bc1fa8d7107e63b0c6ca80d71d7200bc1fa8d71024638cc0af815d23e600941f38ea700aa0fcc76185c5077e01ec3ad8f7f243a01ac706412381ae3ae401783f51ae2009406b8eb9005e0fd46b883f31d86073c2d183e71d4e21a4084c6d51ced00be09181091d2200bc06b8eb900de01847538d7107a23b0c2d785d325c2077472a4123805e01bc753837700d638340338dc5112235c41eb81091d22013c06b8eb902b64f746cf802501c617ac0488989111a26743ae81b30952048c4f4489180c200ba1ebc02f07ae36544488ec29b2b074473b48918392042474880d725ca3ae2084ce55005e04241ebc0611ae1042673b810903a2072c76180731c650426017802b0212013c03d875b1efe00bc0358e0d00de3a9c28885170966487426585c516360774761410982120f6c6b84109805e018c1e08ea6805f) (ReplayFast.packedGroup 6 0x1abc2cd4e498f5a1f5a722c19703d138ee0af8fbc877b1b8c1de4869878621a24bfc1d712fd38d61e7939e9c6716a49614e2f83b24b2a713c3d51f0d388e1ec903c9c3f17048c24e0f86a24cfa706c55321b138262ab93049c03016c9364dfd863637a26efc5571bbd374619e8dd09b030c7c6c0485d80ce21726fcc03725cd15fe0ee857e906f01743b948238a56208a3e4c5d3106d0a5602d87c8849f0a541274a0d8b7228326fac04b255511660f2845892670fdc4994ded80de22c20d5c04b035537a629893909bcb14c41b091972721377e1a187069bb345a484a4dd38dae42541608861024246ea6e8c54f239d373e2ad83510e25372e187835c9b8f14b49b34dc58aae45744378171054e1c1a6b8c5311ae1370e13b917e9b7b0d3c13981371a920b0412b86ab1b6b1cdc0604da985920d926d0c56306ae1c5c09b8d9f9f1e3522252c173094a03c26cec091005a420a6ccc2b10e0d36562b183570e2514a6204852909fd363e3bc856a9b170bfc17781970451361e12c80952611361618992569b0314cc0b34d758c521cfa6b8c0ab02cd35762aa87130e1e0cbc31b8b0f02e53546353924e9a9f42ec7604d4986ae484a0f0c0611f8d01f601e81e100f910e621484390a3921a601585a10b8a01ec434875d0eb61a647bf838d09b24b52590c17906aa03720b7c555162a05ba573c0290b4621a2506c049251d25fe03085dd25ad1ce60ae815f0e71241e30488558bae190a3cdc5b32429109e28882fb0e2a1f8c38b40d18aca1cca017c04f005e0104213404f809e03446ac45c78b8e3a7c1e98e848b8f0f041e38e8881a325fc01780d1077e171c03f9031120e10f43cd45c78106034601785110a2e215403f93bd00c6017c26580d11ca239246fc85c7096628322e3cea311da0f7c72640d190aa01fc01780d100c6171a42ac02f12fe215457393df005e241c59048db8b52236a590cea30f352b9e4bf893693430554266497f801a00e403f490782be089405b48db806e26823cdce1b1c8a00dc6a44769806e16a47bd45c79c92396402e8b20825b00642cd40d1803216ac30485cd0b3617f4321851105f61a849758712809f1da4027821f005e1e6c72488db025a39342e38ae71cb2241c03f897f01a1241e01789070b8e1da43cd8e4911b621547228d49843e00bc0af80b9016e10540ff82251c3616a44d04ae7825a1e6c9e245c7804a171c6c549a1871647647bd40d181a2039c0338db081a3015403c875b08a23dfc6d8806501a1241e0968e4d005e1da43cd8e4911b6013c038821f07fa241c9de8d8b004a113c7f98e591cba25fe2e692991cc1241e0178769087a40c2096c02f0ed21e6c72488db009e16ac10f89071c8a04b40158e4900aa144428b807f277a01e47f99307134239742e785ff036601ac26586c6920f0fcc9d548db877e0f141e593ac8f370dfc9578769801a01fc0228e4507b6003403f80411ba6010c70d80451c8a087c9598e3e8ecb18ac05a862c821316a4963404f805e013c08483bf10aa241a084c1091ca11ce602180208213013c084800d008a010410f8e451ba61ce46d8805125f51ce60ad902e82134f7c027802f0e72182410f802f1c9201543b285c700f21d7434c8f6b0ed2042420a8437087a39347bb8e448ed3087c01781ff044a002470d45c782be171a3b2c055005e057c2e3821f005e057c3b280b9025a02dc20a843d1c9a07fc1128e451eee386c3f7874d00111d962e28d490146087c0228043274a391470d8765017a07fc004879b0f423dfc37b83af071610242a6846d1da91d960228e450b8a087c01784371c9a3db48da47398e722b9a2e3c0230b8d1ce603387728b8f00ac0148e451c3610f411280be809f01fc033804e81a337e43e48e5c809f171c72480d100fe013c9de821f1ca20f440358739004a01e43ae875b0eca3dfc6d8807f00d600bc2db800d00324ef4048845b0ed2383c30485d90c8e06bc0d481a703fe02c420a93770c551da62e2921c8e7317141e88d85244a4f3c6c741258b420e2a068c5c700fe3664724897f046606e403581af1ca20ddc9de807f009e087c9d480790eb61da47bf85c5075e353c6d58d871bea02440688125024e236c39c4d4fa77a01fc027821f00f21d6c7bf85c5075e0ddc3b4875d030e36c46c58df9012212a409280d092ff01fc4bf81b70b8e2b9c920802e95cf2b9c72449978d7a134a4bfd3bd043e056c4cb897e920f39441ee8e448f3b175c32345c780de01fa10fc02f043e171c34f81231ab11a7e72881d11c7d171e0e485ab0b8e064403f80190d3e173c3ce860924a249ba3cece590392171c0c8807f00de39240338b208d3f1a7c0e485c7032201ac03f469f8ba607242d585c7032201fc00681a900320c1417d83010582492c03381c104b2182432f859a8323010c0c845c78246356497b8e1a843f00bc3ce89070392146c284857f0b8e354434f821f06fe0fa41f692af1cf6072c71a8043088235c234fc1c90b5647d210fc5c70392354475581230afe087c28d93c90a12144428b8dc7077e241c34f93a91a9d35462e9916b0492006403593c10381353e0288da11db6038c7f8469f8afe0efc9e4851b0a22142428b807d008e2274006922d1b8e3aac76d8ded1d2a39ec028849f1119171e6a885ab0392174c2ff86cd0afe0efc9e489071a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x465433b943484830d943ec91950df209025cfc10502362e7a120d44d06220ca41aa939d0cee512c18481f704824b1c14f8105173f05940b0852d01522e7a963d39d033a06147efc563258e35248c58fdea8974e7417f8e9f030a511e2b1918b03624dda71fd1952895370ea2283271cee51049618e3f1b8650666ba9249862231e49248cf89b8739dca2092c31c7e350463e8d3d06aa0b2c0c290b3273a370ca0c54438c3e18942cd4e3f8e6e07c419394471c7e4c3c9dd4e3f86221cd41aa873703e239dc1b28e3f0fb245fc8ca8d712885511e188873506aa1cdc0f88e7704b64eec1b287d9232a35c49ce917f28870c9c0ff8cf923de19dc1499446a587510c73b82652586484ca278311277219dc8598c6d05962ebc6e38d1498db2dbc6e38c6ca8a32eb46e38d12a89f31f4a038d3ca89b14fc29e9434a587484c18883630fb24654a258736a46748cc9618f76a8972eb46e386771a25510e73b9441064e510c6a08c7f1a7e1cd46ba82cb062233fc7538364a8870614a2180c10ac60d5c961544985964ee49f0544598f20b2c69b5443830a484c18883630fb2465439b9443032e511418883630fb246546b88e7723b9511619386290cee5114a23d447045d511617f829f020a51140b254438622484c1b187d9232a35c439b8e7723ba158c0ad83110a7e462c33b9443288f028c0b394458a5a344aa21c62904ce0c9c116822b033e4d041ab92c71a9204bc811533fa67e1f5aa20c6e70dca35028a6cc0b17663464296914ca87f35046048bb11c1e0ccc0f68d2b06c61f5c8ae87ad287b4f9c56b81371a9250ee0618234a87306140ad8137069e0c2416085dd03ea04b40e15437859637961888de4a86b0c446748d711b8e2e5aa19c3111ae150be2968166a7332f3c950c55325414aae6b88cfaa1b713d43834e77a5564e641898e7704e650bc19b90daa8630cd47c3542f8dda39dc9cc942d15a636f469d542d8626460a73bd2ab06262eb473b8c78a8571e142675429827a0ecc26754278fae500e8ae8f86a1b70d8c1a687d70fb24574437919521b6500c2ab8ed79bbe3b5c0b850db8fae21bc1a6813721b550962818513088d508e1a98b0ca7ff046c13a93fea84305546a4541f82aa35240c252aba82a4aaaa06c3372819479699e91e52795436e160855321b54aae9558d3aa83b107c871541b81464b8e37a91ab1b014aae376939925564b8c1988c78a5574e64373941706260d8c3ec939925564aee8b491950a66360437a80a30c2e4aea955c1850dda4e641aa86e702b645fc13b94190cde506c320863f2555506e37693eaa833158c1aa8737269e3654320824b161a1b1aa0bd39d109950561899413866e4b82a08c6eb03ea0c22a07cdd1159147fe2ab91fea81b218443691719b8a45c2a05c1351fbd502602e808ca80f0b2c859540586264b828ccd1990f294ff69fe83ad09fa12e2a01ce7314d150067398b6ea7ff04bc98c53fd88e20eb422f53fb824248429fcc35d27ef457c0b853f594a64f9c59a53f385d20ab29f8c33f02e54fbe0ae827522fd4fb6299831f27c605929f5c0c11eee1b5c39b530581aa4c129f4d3411f254a4e065855525254f9e064833f1d854f9603380daa7c746ac84a53bba7c64eec59f53e385aa0b2463d53e19ae231929eecd7117d94f660cf903aa7ab0e449be53d19bb21e429e7c06b03854f2619983b7278b07b49a587d6a7871eb43c153c1952a155454a925702e54eee1658b06a773465c1b14ff18a763fc28b1c0cb0aaa458a9d8d15d25e14eb63ec8364a7571e642448528a753182411453a5864e0bfc1488226a73f484c9705399980a4e4696b83b6a46748cc40180671a914cfe8ae8850a66b161c93a52c39f224b0c401530983d60c22983c2ff05e20c14934530581a6008297dc11100414bde201843108014b9e6ca8184a5cb23cc2cd52e39b7a0612970c36325af37643ec52cd8dea3a5674a886c8ef71aa43bd4da9a2f636a2965c27500414b1e2b192c3826a05f2957c563255d4ac68bf82770b354abe0a8817ca55745fc13b929992d2166a3d9c851067e1eca949ce7306761e0c947d15d02e514be18e852f0c321bd443591491bd13b6e35d8edaa4df489412c41fd881a103c0fe451b8a12146c9e98444a4db0d5437386bb0d6a49a69498308a4af032c54a525180864ad2925c04321ed484e1999212a4930cc475552379bea1002916c0690801489603381c4a42b465c1b2521386622f3a8f3c35523cd481e13b8308a3ff03240b951f5824e05b2674cd7119d1476660380c915a9473e2c585870d8d46ee57a885114a5461618481f50b35451e2368cfaa25701ac40150d9819a032c53e50bf980e214456a5083808a0ea232ac6550b3540f624190d6a00f10141fd806323413fce03081be9fe30e4421f4fc7813607f27dece7317593e1e065855502e53dee6ca80d701813dde2b183570e2d3db6320859a9db71ad42cd4ed58aa23a8a211c46d08453b4e0fa92de9d9f0cc48c94ec38aa205ca75cc33502e53aae1b08ea78fb246546b84ea38196459274fc63f25bd3a563f083629d230d3c1844e8d808642fa740c1270aa205c273dc513087d39de19883630fb24654739c53326cd39a61398e65826e0b02730c1f122a939660dd859a9cab0bfc1174e51852208ba726c22b045e07c413346af8d4a) (q (ReplayFast.packedGroup 6 0x89c06c8e3b287e0a740ac4e3b8036053c71d85150a1e1322a1fc0d90d9a46740aa83bf1c76392c72f8dfb00b643f2a0dc3c31e294fa60068015064e068411482270c4e02e295dca53160e0cec18f8f8725761e42971c31f257545e605194409ccb0c7c29992e290ef4f8c6c04705a2f23c1a1bac877046e0dd43828e65036a0614193827302b650440cb8237124e4fa409b81e928d60b02732c375030a08dc1ba8bdd18b60ce443b8705032e3f7c9f48cb703d2174c0e3806700d605f42b094488e0b5134a0d818504e62f74732806700d635241608cb70d0e1c12732c27303861774732541b97ba2c440e093410ba6033433f53e9832e34e4193815728360a7a1bac8771a72517443b8d3902fe0dd2793ceeb1e4e03a47cc53099b664c2411a4375864e0dcca2693e904e651d416083750bba070c0338019287e3d9486c867f9dd651b47c943758d0e0dd433f8a530d7a38245a1543f84e60c9ca1f86b10db650441ba8d598d3e3562a3ac273289a0c9c0358151027e04c40e1829f06ea164c2e9819f2046497418494739ab6390c0e88e52a7d307049a481bf2682174c035946f160e19fc7b793e9054e3e7aa37d0d928dd51367f9806104e65132a38ceeb1dc60394781546f9dd64fa4a36c1d11f3551ae32794698b5a166aa2ec197064e0c7ca0d829f020a5172a0dc533063e0bfc6c5918f0c2e506a1bad3d106e9519686c80dd1f2551564309094a88f3f3c2ff8fcb8b9e1c5a777c33f27a247fa6e4c17f01b921de43b94471f9609cc59e945506e2372416085dd0386019c03094649dd33ba477681cd1ddd51967788f650db23bc26e6cdcd1af6038c6d24dc9a88e0dc443b8fcb167a09cc0358dc903860554a3254679d063b340e68e3ca8cb0c9c0a8829f033e082492e83091d063b34a31c1d11af9516e3c08d9e9f9721dc0e08ff32682174ca2a8b3d28b63bc686c8ef11f9607447d754618bfe3f3c2e78710a8bf173c361545da7c645f2a2dc371288d450e6c0914301d551662a883431ba2049c8c8545786824c5aa2ac17f288d514e1488308a89f4904829544d838617740aa82c08e0b0d04382544999561a5c382544790ee099aa22c10502b11c1631d8704a88345246c0543f8cde1aba857cdd910e521de11b826119611c1638288770f6242baa1ec6370e2950e601c82269b6321349f7815f009e4ef40108617016a4f6a070c15f01c236c2a0cd31d26921c42946c0612519505e03081c4a7eb46540b153f3877e17a29e1c1e900c2415a11bc35b046d45361aa914ca7771aac6ca50af8c7642ba917c6b102960b028b7c3630fae1a5643792a08d231a4434a916f245d4e669a48767037e48ce03584cea15f033411e4fdf8ac60d5c9194e3f81824abc31b80c3047536f618986f284d71af438b423784d60c4411b83371b7a0d8c71f87d8957f29a46e38abe84d73f7c11b8dbd06521c0c39a8d7504d6046c0828311066e0d8c85787d9232a14b467450af866e42ba963cbf30fb145e67a180e31f4109ae6de86e504d6505c6de832904d609cc14f81970cea198c37294389f4b48ec8ff426b84d607c46de8329046e0cdc7d2819704b608a437c862921660c44a2493989f4b36f419482370e064eec39a941884d736f411b870322f21cd419b8329032e0a7c6ba8fa504d64b1a7d2cc7b179e31941888d712892465c7d252c7866e4b1c165831127330d8c8cb92aaa58f0d943ec91950fae0cdc18887bd0dc64aac3e6868b27e54b0e1888eaaa1b7436c0b35179846e4eec1b287d710de0cdc9cc83650fae21bc19b92c322f2301a961c365019a1f5c3d683370c7608f28bcc68b22f14ac63c18dc69cab0c9c72a829ea4eb1f5c43791798aa61c1a8b2c64102014536320863f256142be9dc8164846f08dc7efc66b1b7939de2ea92749b7b39dc69c4271a2f208ba120c2df046908de73b9441048208dc1388d3b04e60ca42c281849a574ee46e34585869a056c09b8309049a3522138c2731a8236f4707831115ae3b546954237848239dca2082710cee08dc8a6858504e60ca40c2835102b603046ca83090c22035a11bce77288209041388585065235d411b8c0b19fe370e1888333173f4ee46b842378b0a08dc0c24af5980a349c5698cf927ce2b3e91d8d70846f0c441a8832904e6056c09b80c11b2a158c1848d490bba18dc30881eb1f1e09bc0cb851f053e4ddc08288fb02ca0ccc9e182368c0f15448b245858e6a06141a882730652056c09b83091a92026c9f24375a7ea2bd2138c24104e639dca208d4118120d447078311066634ac9ce943f06c60c9c3eb830922ba1eb40f5943c84df462c39e4241a88a39dca2092c31b8634e433b824118fe2ecc68c8331062209ba120c24106aa06140608d950c8209c458686630d8d09c612590b284df0d748cb8dc6848351141b287d9232a1cdc194873506aa4e74188944d173e4b1c120818504de09c4184829f03ee06741268fde84e3158c8c58277289609c430e8ace84e30bfc74f944684df158c8c58e4106ca1f648ca8311173e1f5c1948355289e19dc184829f18da07ac0fc86751bea069c1989377266e42940118043007a1f342df864106ea169479e8efd031609bc13890af014a001c3038584a89f0d5417f944b24de18fc9bb544b8c8250d62ee8f7684831cdc1b287d9258e1cd41208268a58f) (ReplayFast.packedGroup 6 0x1cfc103867729a2030ca6a8ee705fe09d43b580f308d252cc30e86230f0a499c1fd837d08520e549bb80a129551dae3b5876d232a2afc63683431b893b9e77394c982ae5322a6ac2a92996495c194873f0c46081c1a38373101a10f43c2926707f6534ca598f1ca9a700e40f054d181d61dac3b6915d232a2afca66c3432795495e07080bd172e3d2c07094cb017a2e5ca6682a90cee05fca3787890ede03cc075914724ae533e1668b3ca99b2dbc5758baf059a3d2aa65c66b055104761ce811d23c15326a50803d053d531e1df8df8a98b16442ff54c382b61b9c12180c0a9833b5ca2a54bf8762100aa5ec33106b94a4e5699293175952ee2ca858f0d8d52e624594b787224782a5ac733216552ce2388cdaa96316cc31654afa69e1c442af85dd0d8d52b68b98708a95706f401054a996863b5c52954a78abe1c5a155d3210555456e99e83430aae456aa52c25900ce40baa51c1cf1df9528614f8e2b034d527e02e902ea93b51c40308f26a8db46bc0d352398b6e18b272cc66f0cbe39628c8c6eb24710aa669c944928d9051e43791910dc60cec8ae886f27960aa406181470f99526e437933c828f07ac12c4141828e0504010549980d651c2a4bc33b1f0d0aa619e85571bbe0aa40b852078dd2481aa4acaeb28922d02a38d47104b14dee87b80b7002a4deca38c5d90389474629d91d0972f02a40558b968dff026c37f4f27a8e23c9c07180e71e7d524e32786050cf55246249851ca91f0c3c1b1522f869e48ba97ace2b25ea0a7aa46d0d901ba0dc47c94ed78aae0d0c8ae886f1dad4cce1a893329c5716ec14f417782ee38aa748c2731d21522e0f48061038d07f60fe8308a91301c4078548790de377aa42c33706c54a861a092a0a90702a40f68204a903174c0e3547f826e51f635582c0a87b0324a1e4207840e0dd2695c311066e34aaa3dc4191bf151e629d843ea8ef13d43844a698ac2052c0be420782fe29a4a368c0528ee2b4c38e834b03da19dc19080c9287a1e9c3c1831b015251bc10386170e7d50f619f915d0f5a05cc11d8543287951de602867701c22b645698d3b23fe51d63c8919528a151be18d8dc719d151b60708baca8d717743614a6982fe301453494491a714a3e739878322ba4f9c6934a6981c22ec40708a69067e0324947463d8c7a01eaa2ecbad15b22b4c739944d8f0645748ff8d3aa51f42549478860a8934f8c73947b18f2a1ec411a51438152450aa20ceeb1f26072c7c14fa59f4a39ca56cc33f06822b62a1fcfc7061150be0548bb0a7d31404256530f8a2a141c256528f8aaa4a3a8dec41f23793bb60748eeca513158c8c54fcb8b9a3f2a8c7c46d231d46ee0f8825b0451463e06680ee9c770c44a174a758aa629d241ec8471079362e17f9440846f1b946ca80c10ac61754137412da3fe455c43c92a081c30dd411b832701c20984096834703e24c3c1b9412d864e08dc07082611c760dcc096930f0cc619d40fa81b5253104b611b80e1064e098471d83730df2065c1938d8b04520a7c0fa86630cea055c0f485d3025a071a71dc19704c20c9c17b82f9068a0a7c987918f1aea38ea6d8d28906e509de2c985970c85038659e823701c209741a386e504ee06e44b48db084ef08dc07081f104ba0c9c1a3837302fe1c7439386e5237609dca1f85d9038a00649f4884328830a4c114543f95a61d540618d371a76503e70493ab8d1631e2984c327033e50e292ecd3f059a31fa8ddc1f1064e0c2402793bd0c2e4f6c05a91bb25c635628ddc06124ba071257ac5d90c8903860bf80e0848345748dd40e195a6038411b871d064e35d41208c050cee31e44318d1319f22bd469382e127ce15449d54241846e038438e834b05425062070c0e106e22b4c6028d3b01920cfc8ff87910f2a46543d88237064e35d412052e38ba63d92120ccf9048235c2070cad325c60c9ca07836b18f234ec13982370dca0c9c1a18c05019247fc070879506121ec439d9308a81f0dcc1a28c78a5c72cf415081c126823fcc2e9946e852302ac0b14237852208dc1a3835303094aee18f8d70a32318dc99e4f6fa7c63dba7e7c6891c113dbe082896d863e45f211bc23719620a441a282f905ee0c9c4b68f6f032e463c114829f0b66065c3b38e3b0c4210dc21e815703d20ff42e981c70bfa197c0964f6f85220d141a48b3d03824d047f985d306d63bc271dd253002a071c0ab85d303d1374e36e872c92db0da414848c98f023dda34fc3430aae464499e4375846e32c2148c23719620dd469c829104ba5172148c37512da06e4148817f064e09741b98d390e5a1b9c4268db1277a1dcc2c688e31192028c8f38fcf0d3e032c8a1496d9a720dd412e817f064e0dcc95d829103e21cb4373896d038a49bc00c806127d245347e78d5892db0dd4193825d06e61cb40bf8d390c8217743aa81010186150c569896d02e60cec63c496da5c61e42148c32706ea09741b9872102fe34e414881b9037625b437585971b6125b6139866f0cbe166c464896d0686155c6e9429186ea0c9c12e83730e4205fc0f88d390f0a38ec12c86370bb2071400c806b00c24fa48d8864310861bac1148291099e503c56c8c7f1a5a032c0938f6ea81f31e4857933d281d0a463658159052249a428b8511099538ee3c28375064e09740bf81f100ce48942c385dd205e))) (q (ReplayFast.packedGroup 6 0x346409d8c4718122ec456b831710ee07b4064833f26961e9a09dcc0528ba04ec3908d3724ae3bc209dcc0528ba0d141b982ef10c62c1c09d8ad3251e2ebc16990b282771aac09d86849a3334e40df834506460dcc7788c051a321c84a32925d85a634da68ccd190e5947be56c87830f1a4574436882315a605b6064816c9a332b64569925d014603248f79105212a21848ae816da7ce47fc0b98d1902d947be06487830f1a47bc8ae886d27ce05cc0b688231a3334b42a181211a321ac4908525da89a360292bc2d328c947be18f85330f061e3476b886d05fe4b6437a51a98b6208aa7c6c1cb1f193f06a5b851314992c1e0708bc516c22c1c54591a91ce504ee16085d90276070a43bc18f29050db6070817f06da311c1698d3c86db0db41698c0723b22b5469f8ad927a24f2a1b6c0e1178a31247778a8a837f2cf469c8c79037e0db418588769eb319b432e82a890ef038443b8f5896df16b4341436d837e0384191836d1f8206fc191830b23de495c5b79401031e02a43c1878922ba1eac10282e502fe4f0292bc1bf06460dbc1b691ef058a42ca8f7c0e116c239cc3c1915d01c230640bf9497151547961ae91c9a2f646927e0cc4718fa0b147e051a983da50f43c151479f4e1e44a4b41bf967a06fc69c5105862e14b40868164837f03840df8877220a316c96b8364a20b06fc0708877063e3d667ac8cb09f4f0c7c299919522d23e9a0dfc1bf1a713f066238bb1285e063c79e81a320d906fe0df8c7896230d0c8f241bf837e0dc4588817f25263ebc8ae949715a53a0619d8e809f5f0c7c299878310c23e9e6c091a90de92c46588818504ce038443b8fdf29692c460bf81bf162252327d2c353298603046ca824b0cae35247a5c12f04fd2c465888c789e13073c880477780961dda5a0d3d127cd0abe0938551055e4c840b84b1181c20b1462141bf837e525463c80e1037e428c5a088771622311c5d88cb504da063c18a833116fb0d748c6828a9623038443b8ef1063209b45888b7d1b5336a484a4b419de20b147848b4117613c260bf92929683063c8424b11831e39cc99d8786960f03846238bc515162d846248ad91f4906fe07081bf1e123d2c57f8b1116822c1c7b6c31905863d661988f2a9e97038443b90b30f0a091c12490f51f5e116c8824f09837e099c7844f4186263cae96b835c9e1306fc0708f0901c221dc8594f0995fe2c445838ee3858642ca43bc87718320b3c62d4877858a0b2460f41bf837e0da61a3825d06e506fe0bf81be85d7472414641bf86d206fc0f5941901c234e463c887715b22b4c37080c91de208d418c826d05d521de3708bc518160c64136833d1f8242520dfc0e1037e21dc11786171dc62bfc5a083190a661bd412088609de303846214ee3a6823b8a773c66d0b3521de05188771a713b8e7f981c10ba63bc20dfc0e1037d0da607082f906d231b430b8d39037e089c6e2c0a31cc906fe962800d037d31b6116822900864b125cbc50d08812cbe0218041053d238ea4387d68ed73d1c78480e31f4d109e30483758362190a154c63f1ed9038607083748487096413b9018840f11b467c40bb802a003405d40e1840e0d1c15483290dca1dac38e867706e6097c070827304864d0c33a87530c2e144410f84270e26238c31f8eda81c305fc5698c7901c20aa433b9475292d090e1a385010a12090c3a2476b840e1dac0d6820705520ca43b5834702fe097c1b98727157f34ec5698a539a6e032ca0748f3803a004c05b480d828e1e0a3b5c0e1040e0aa43728329068e1dac4798273101a198c33a86f9157e187459780a914a52cbe103834705520ca407082730df20dcc37288f31b4a1d4a575c557068605c255fcb970c5e36948c8480d81c2081c15486e506520d1c3b588f304e620345cb873f06e2198c33a93bd0376464405492e4901b038410382a90dca0ca41a3876b11e609cca648677299605fc406873f06e2198c33a93bd1e7a3b8c8c88a5318da2cbca5492b094a706ec97248f384e64bd408b8151016e0b040af81f72469203607080bd101a3cf41b88f4a901b038405e82a906521dac13994c90cee05fc10383470dca20341b893bd1dc60c240f588f3063651bc3c1878929521eac0e5820491e7081c154832904e64ef48c880e111e606ec9bb480d865209cc1a386e506e64d0c28487528ed734ec4068371299603843b580a917591dae154832901c205fc10383470ed62bac79e476b85520ca433a867701c205fc1038347157e294c575876b18db07449338f408ed703840bf8207068e0aa41948ee30ed60bfca644aeba6f6003408b92f505fe40bca38476b81c2081c3b594d101e6030c234949c957f2dbc57582cd175d203669d82a9065205fca658abf18da1cfc37691ef01520aa40bf94cb06522afc636873f040e0d1c1b98dc51e96081c40690ff01ce091c7d74dc585521bb40bf94cb06522afc636873f23de081c1a383730cee3b9c52981d10f923d62529cb0714a62cbc19e8dc525613b9ea6582a902fe0ca455f8c6d0e7e188c0c88b3d03a2072c93390a098db038405e8b9718da2d0c92e8f4a98db038405e8b971e9603845cb80bd055219dc3b58c6d018603bc8a394cf18f131b62418f5701ce3caa55fcd3b05520ca437692570e7e47bc0548abf29aa3d2a55fc0e1055205fca6592570652) (q (ReplayFast.packedGroup 6 0x34f264ac0e1183e32cc65a8317234a31fc430886b194221bc8a494571ae245f46558c95020a122c29d84ad21ba461a6f4c31122dd2df613682c316f933a634384ce8d2b325434a8d7098ff44148d58822957f0d8c8cb91048fb730140bf87db157e32c25d9ce4904712afe0708c431f7a0c341b187d9232a44147c58d128d2b1a543c147db81d605fc7de87db065603846ba86691962310c18683630fb2465453bd10519d121d60cc808503d11f6e0bf87db1a82302c9c88cb68fb705fc07087db18122f145ee8827862e504a3edc17f1a724e446584463881211b4231446788ce34ea3e0c72706e50bae08682ea89eb066405a822a88cf18ec60242e5807202e2143c279058103ae0758bac85070cdc0f7c2d106c1058634587c081d72cf455f80eb030903ce16182cb188903ae43a82871766038453b80f30e32310c76b80a905ca0c6c1b287d70fb22cac8ca936702c213dc27a84f9020e042c63c833104da0a0c0c481ef18fe352406180ef01d652cc1df88270d0e3ddc31b84670c7a014c3ed446786ee119a63fc26d02421f6a3eec2d118f51ea62b0921081e721d453b80a906361ea41b187d9232a058408287dd0ede1f5c4378c7901e6056409c8c7e81e701c404594b301e531fe69d8dd11a4d1ea6198833718fd1dc604581588edb1dc41b242e586361db43b791950f521f740b0836306ca0a241724dcb810a056253bcabf19610a1e59e8abf10ea0a1c6588c7906620c6c07087af18624ee46f447af98f20b0c9244287957e061453b8bb310ea02a455f82871dc64a9c65887af18f1209e1988dcb0fae1ef413682ac8f5f365434380e10f5e501c62247af86620b0c6e58f3d0fae1ef441381210f5e3522771c15b0a7e1b943338cb11dc6158c0608d952316190431f924e9dc7038463c928f1dc63122947c33106a602a418d80e10dc6310c1419485058607ac79e87af04b218dc9474a77957e0614143835310ea4a4c95380c11b2a092c3208b0d14ed4a9e55f8d371a7632c418d94850fae1f64437919526ce13d49d5932ca5272afc1438bb30cce4a4c0608d950c8218fc3509298a52734ec18d8cb1290a1f648ca866928a11ebe87b817500821eba947c3370fae1f64437919528ee4d9a69fccb705a234fa92bc0c1049647b609b8d4890eb06b414347c1867a0b1c1368ddf10ea1f041564abf967a2ecc14391ed02fe06b4393871d157d47be32786c2a3db0a1c5d98325167a477e1a391de9dd714c421143158c2e4d0a143cbad050e0c540c2428381520a0a135c35104d50a1639f861d0c464aa2141ceeb0fb2372c1418284a2ef0d141b9431581c2310c18a8c04a28717442cd4315850e2ecc8bb871d062a0cfc5694315a1b207b418a91430f2218dc56987450a8605ca8bbcd3b03da0a1c56c83150f2247fc5694287850e2eb28a1c1ed062a4c0a143c0e118860a1c6024e3f85a20b0c6038bcf1bab1c649dd47af8072056218ac0a9232a3bac27c9366850f0c540bf826517660a1c38c91430f5d1efe00680da8f5f07b4054831b06ae1ebc14287890f5608141448dd50f7e4aba142c0a906364d9c0b084f905091efe0f687830f5a50ea3d7c1ed06360d5c7208eeb0f5e1efc3ec8363196650ec6a48b0d024204dc6558e3f0d1e316a143c28722870ccc65842879b2a1a1c060863703da02a418d828726ce058427c8eeb0f5e1efc3ec823b018635240908137050a38fe1ae917718b50a1e0f683570f061e243d687ab1c7e08146ea8289050e39043e6431581c2310c0bf831494d30d3c5344315980a02a418a81ed1f7a47b49b384f91dd6450a8f6cfbd232a450e3ec836319610a161448285254e08126eacfe51baa0a0e18a82829f7b0ccc1a08cb69f57193c9ba86c29dd70c6c8ca87a90e8605841438204976734e45d68e730f1a21b45d94ed785a20b0c63d4da18666372a68cc24b04c91bfe247848d04fd094612886fe85071e0c3c487cd0f560a0a5d9d1a51de10a0e174828304091d2e083810b0e952ec62d991ec975f1aac6d04b6182762cf25a0c3431f0d04ee0bf813a960f46bc0d4413b827634e21b7c5b1035105b605a80b3004247dc13c8131263104ee0b68371027606fc1a280e106de2b4c7788b071a761c8469b82d3214641b40c78bac960f13443c18fbc86df05b41b8836f027606fc1a281f1160e1b9c39080e1188634dc18c82d3234a219c43587b92292360405193bd23592c1e09d816d06e20dbc0df83450cfd2b5e0ab84048cff2b4c11e8d3a82db05b469c42e585ca08120d1cf43034641f20b6c13b02da09745d68ef1031e39cc3c487ab0f064574054831f168105b609d81bf068a0dcc17782f1064642cc0df80e115ae2c1c33f807102da2d8492e8c4296c3095c342416d82da510233fc0e1228619fc35586850582095c0aa8eea968308141728f8715a52c1e0658ad295af2b4c56b8b0729822eca583ce730f064574a668d3a95af030c12c863728aa526c69d4877839e42aa33fcb6105a62eba268d15d10de3b5c17f8b10847b07c47d388730f222c420b6c4d10cfd04ee0bf8d39037e04ec0b6823d18090db60c6828a847b0dc41b64239847a0b9411c436d90c62b4c5a08d2682db05b460290d91a760374324863b1f5505b60df8ef1180a0db456c8ad323de44149e8816c8f4f1ac409f8d7f099d04ee0bf81bf01c2) (ReplayFast.packedGroup 6 0x344a624c31106660d8c3eb87ad0fb2056c37381371a9208e406186ab188e3284720932b0f99306656a8209025a03ac9dd8c19180e0b448594c19a77635d41998ab586220d8c8598ca10fb12a562db862a85d70c5c17546958c5235d43398a950d290826120820903090bae17591048f5f18a438586b91da620d235ac1371a9214f465a8236841303841048c428487090c6188c491ae1082609686b501d62b5455a82090f5d08d604e8412841303ac09686b515aa2ad4909831706c61f648ca91051a262b5418b80eb025a1ad455a921306c61f5c070815b0ac61b9c29f918b06ae08246a480c318320c240f587ad242608d46024ab5862e04dc62d8e3f06ca1f648ca8ab527b9316e09b8d490186375418b833318b631ec6b892ab14ee251c168853d06ba1f5c3ec87ad0f6e311c11b8239196b1be4339828b051a06340828cb4847335240618238996b1c2c76d81f50c2a08bc04e82e502b108de0ad823722a531ee19993b898b704dc55a4c4785d208d260cc78b179f006c00b80da8413056c09a812f0f160c2491181f30412408c8fb8085073a0132591c0ab231d2b561208cb0956b352431481b303aa414a54ac70b1da63b6a11cc2391eed29f635492108d6b090435a8184924f1aac38b46b581c2310c69c82410d6a0c5c9cf8cb08d6b04b4075824106321cdc3558f77026e35240d981b503aa513a18cc12d018236549dd86b50631108e1c884848633038473b867c848304b407580e1064609040f8825d06321c746ba892715fe2c8c18b8531015635c43c487ff0846185c636492786961bc219cc33906110c66075812d048205fc18c8b3c8f1f209455a4319835a0c8c12e80e10632311c545914718310c660d6834b064609745f683190f1e34f41638c7c8f1f3ebc8ae878f058e31e218ccd3903e21b9c8d2886b2292360405193bd06311e3e56a949718f50ce63da81f1289603046ca863f0cae166c13f88250336006c00880b9044d0906096834b01d60c8c07083390e3a35d40bf86f115fe2c8c18b85310156059c12087828de30c8c1308372846f187c11b4339967a04b4075878f06710c6618c91ad045a1ee430b88670de10ce6191826117da03840bf8339188e34f463e82c728c90ce60708c43063e1b840bf832304c22fb419c8c0714fa2f3c8d2826d06760b1c430886710d61f343dc914903d6249a19cc31f0dc20d2c19186e718b6360405193bd196a4694430886722ba1ee454a833904da0b1c3e681eb23592a5654a833f1f0d32d69e890be992b0ce48994c498f121dbc8c7478f81c2310c09680eb02fe312469c8317064609845f680e11bb21e4462d917d051242fc86c80dd1f06066c33e86b51f3e07643c74c5b8f1a21b48d24c4981d60c8c130817f291a45da11cc6370471307e35e9210981702d41134bed86961c841b94b11a84e0d82096c12d1a75196632c849304fd249e6c092f905151f76195862918d908f612e8347064608f2096c12d16790ab634588e2825b0ab4096818481e71f7460f80f318311f7649380f30fb9249e65982c718b5109e19b94ac86eb3c1c7a180e921ad090e0558c30825b04b407582ad04860cac0d683750656096c07094b518860b0c658437581c2306462d882718f9090e096835301d6096c0f88243084e468c113861f033206b4493837523f1249e070815b06a607c437283090f6a189430f930514a606c42cd442781c20d4c0d6842723f206c4493861f0c85249e0f8835302b61b9418491bb03ae1e2c12780fd02b1109e0d680e102b60d4c0f886e506121ed412d8b11237618a430f862517d9090e075812d055a096c07081ad124e090c075812d04b6468c1a98c0b084e47e2605c73301d604b40f8825b044e302c0f8815b06a606649828a5303362ad2121c12d055a06b412149279216249c4b58919062e0cdc7d382c309812c4606a80d306a6056c0f8819b033202e45888020848704b4075825b01c2090c485892712d624647d382c32759090e399812d01d6096c1218c0b8906081c86b4243825a0d4c0ad80eb04b607c441280b50166302c8fc91b1108606bc12191bb004246440eb80fd01f60562605c12d01d607c405a882506a6056c9828b1194a62ad60f881b104ae166c31092de94a71ba413e83088f7b42bc38447b58b32007c13f467f8036004405c42ad825a03ac0bf867f0646477c1a380e1035a1cb4621825b03e20c5c3da82ad0f761e0c955816127c11eee8ae886f16210ab618b8a9515aa2ad419e826d058e1a2c6b887830f7a0ab23dac25b0c52468c8dd80a3031a294c18b8a9515aa0cf413682c70d160a2c3da87bb10de452486d467f84b60d1c19187c10cfe34e25f6c6530f16090c008903a825b04b469d4ad9861a0a0a096c12d18091a5616081b305fe05b4116412d8d2a2b64096869515a52f76188836294ef0c5c53b47db8686500c43046958fb605fc39a87db02fe03ac0708c95065635d434a8bc51816301c5ee8bed062e3a9c141469581d632541958d750fb605fc0708fbd0d2a312465b8d3f19fe0c5c755469582fe03ac64a8fbd065635d40708695183e30c4655c311173d1a567de831722de0c5c7de832b1aea1a5264ac7db02fe038464a8bc51816301c5ee8c09062246948bd8282992b03847de8c95189232dc69f8d410622479264acc951f7a37a2650c2d11bb2)))) (q (q (ReplayFast.packedGroup 6 0x2ca269ec48f1a7939de0ad8e9090cb149c4324e498622059a68bc3132909331e30b804e9517124c68b4129a50e04a24cfc47b08f233042718cc6933b267c545899c9a7f34fc5084e3f8b5e49da6f4d15f291d362e64e80ab140d35d619b8ace95870d141a38766957b2b0c26e84e315792b0e56184d5159934d61938d8a9a2334d426e84e31a2134d669a84d51a45355629f843e9a830c449cb47cb8a961f2a69fc475143532be0ce804c991332242738cae9a7b09d479c4d1784ea4ae267fc33506c527165ec8d71138933f66fa829d095932de1939184996b124435984cc9967507487c4ca180824bea64fd1951bf929262da9082859b0b345248a570596291a63ec117009931ee031803d011931963a8817098b70cd48b04c499db61c5a623c03d281130663738273237d302e0ba8158933f11ec23a899e981316e433d4a7794ee32bc2718c9e97eb04e42654b9fa5960c225b0c7d50ad52c8e8bd8364944b4e3451284e714152b862c885870cf52b56032805d02b12b1657084e315892b3e1898e951b792ad66c2831323252aa62b5875102e52a4655a8ca509c23232524c2d505922a62166ca4915520b345484ab589ce138c6434a8b88f22c5a53bc4dd09aa3292521ce2b0cf525ae00b800d023d251e32e8ee6923337f48cb948e904f0cdc8b993168277056c09d817c862b01ac265421f8a120c5410f47ab859e1eaa15bc2b70ea51efe24986568e771cec91a42b980d6071a09dc30901fb0ae407e40eb827603ac0c242e980ca290c0a740eb81d607241748d9528b60302346c039207506fe00787be827706fc09d82e906961a3237ac5b703521b26007800d01b119568c586550a3906fe41380eb039204ec17486f504321b2413381bf03091b2607581c901c20d2c5b093430a0214f42dd86c90e251bd648c86f503091ed616782d319651bd607581c905d20d2c5b086f50e261c4428087b48deb0ba41a5813b01d6072412e941905d203ac0e4813b0d76209c48c825d0dea03ac0e480e103860184033894712d647641698a8b01922f124b5cee903a23e324a3d0d91f0a3ea40e78ee8923303ac0e4813b05d205fc13381bfa4ae06fa413c2e9104e4b9c17480eb0392209c133813b0d5606140dfc0eb039203840df832b1f4923ee13f8308904f0ba409d834b01d607245b0882704ba5062413c2e90d561a148b687b59aaa4d0a3d5c18f20d91e3e20084848f0f4c1406b46f5869616b4a3040fd81fa195e32b827e855f0cec1574169862e14b40b442e99a7603841748c4286730cdc65542e985d204ec37a812d06711bd61748cb1104e34e2268d1690de50ce66588cf9066e0c345cf42e982760ce40968cf9062e35c43c1915d09a207c41a3825d0f760ba2268cc050682134219cc33916c113468ff82e982fe2b4a102c34123fd04ee070813b1885068e1a684d0827704ec19c835b04d203840758bad031e02a40d1413b9de204ec19c8bad01d603840c790a324ba421209dc33901d632c45d6818f040a04ea147c60d1f8d08165d680a901c2310c18b86691a26514408687890f0e1eac3dc820505d20a3a35ac325068a1f0234ac26d05d50ce60e480ea851b0c34146424386261bd2120c6a309221322104c5870b6e522a103c7910f6e0a320b6c311230504b61958d7481d72cf41208185041205b4075812d04820ce407081ad0dce07c41aa815b04861a54079825b0e6e0cac184878f0d6a120c10390a88f1f056c0f886e706aa0cac18481b104b63ddc8f3865701a61e3c13f80110172510c8d146b58656209432982a88d2b1c6469c4339841209043768737025a09040b68ef112d21bb463f83391a25108e0cc8c0a86733d649f54209848208240c24319959e3e1a177d15f297908260b681ad01c203ac096816d04120bbc1958d3885df056c12d835503e21b9c19c424392d61ed410dc32b0611082677880eb025a09040b686ed15aa0c4c0708209035a03cc56a91c906c908260608d9504b64eec350821b04120cc448c82a88437096c0cd85f703d2095ca10416d967a09040c28241043603ac0b6832b025a1cdc7ef82ed05de51fa10dc21b1de1087624290d6843703ac096824102da086c658832b061608749098208843b4eec55a90b306660b44603421b81c2310c0b680eb06560c2c1208243043632c490986948437090c0b680eb043a086c096856305da1c4c38a832b06162b5490983630fb246548b49105234a345c11c840d01ad090e075816d06560c6211cc53b088e108c22242378b721a020b6c241030a2b54188812d01d603840b6823704862f1211bc31111f608dc9ee8e3f242908de47d8311066608dc38c83630fb246549558fdf05a20c4419983630fb246546b8894714ee1edc3eb87ad026e352411c80c3188e1ad211bc33311f60c4411b853d14ee1e248ca876f0fb20d741618bf5164631925fac311066646543ec835d05a21e243b793bb164633ea47dcc0506660c4434ac3630fb24b5c8ca8d7119f905b6778812d02da3f7a104c3630fb242cc1618dd918f905b6096835715aa082412080eb1832312447d816d1c7e0d943ec8137232a1a548828bf482db312447d8c0918fe2fd40b686ab0e6d05b609b83571eee0b040d982ff04f605b41168627108531260ad86e706ae158c188833306c61f648ca9105189214fc8c581370d2a) (q (ReplayFast.packedGroup 6 0x4a4c14a86eb0dd216ec3d1859b1bde16fc661412591c23d6c6608a9501be3a1c7258d67005617042cf92931cd607448da883b0d321a440928d97082a4caa660ca9501be4a4c14a88e71d0e39ac36a8e1f10761a6441087a31bc1239e14a88e69633055c6f04a9581be2a5475492391c952a5677893030dd61b9c42a8a9524723b442e08b191d260a543d18d4d1bd61b3440b4b19a4720a544738e78952b397c66648e787de31ea470c0df1eb63a82319c4511b65086637586e50b6e086431948df91ce4b145a248dd86e21cba348c031251d18e637586e515290b5e2e9859a81bf4a4c14a86e90dca037c58c85c50b761e8c6a6930f0d9a1a0c14088dd0b423da440b883f1bb61d5c16b8df10dae37ca16bc3ab06ee1bac374850f0dce145434384b10992238459d88df203237bc31c869105ad23762dd86e9052a1e8c58c85c501be0eac94986eb0a1e14546ee8e6711ba132c701805b0966487447087f50b3647042ee9261054e3a6246ec5bb052a1e8c94992f901be37740aa83ab0802358c02a929d0eb63dfc46e90991d312c6697c8e8f01be0eac94982950f4635349878de7093e2c6499d840081bf4be4949829501be33047478d6f00aa36443d18de7093e05643e187811d9133066608d918d9a35362dd92f49983171406f9293052a33046b18e47264248e474b8e931c3e20e47bf9099243a3a643c08e029983353497c83ab01be1004a3992391cf24a4c14a85190a0e16ec3d18e8d261e376c2238cc11b21353697c83ab01be100494982950a32141c0e894731ac64b6491c85bb0f463a349878d53088e3534660c49f083e330206fd2f925260a5401e85bb0f464bd40d386cd2676037c2d093411bae48e42b382171bd637bc6c18e1f006246f206fc29525264be43d185bb25ea4cec2e286cd255e391c2b38e971c3e20e47bf921d08b6380c6dd824701bd4d0614a929325f21e8c2dd92f52676171436685a124e2208299dc6cd1d1e379c24f81551c1612cc7c4857d09411d06258874111194cae10b80bc91bb1bac37488dd0bba166a990c6eb0dce092457a52d9a5b235ca73cce7903a235ca981cec52472394a97dc3710e654be603992f90bde1ba437585b10b364bec36c86dd1dc14bee1d5850f0a2a1a1c25884c912bd4be62d892f5852a1ba437287a3261e19ea973c63b19c14b6691c8d5aa58b17bc2cd51bf852a14642839239237e111a949d2c525260efc96c924724b94b9614a85190a0e11040c8843ea5b34b641df82950c064b1494982950ce21ddc92e52d9a5b24b149498d6f079e3a9296cd2c525260f941e68d6687930f246b583d11d414b5695487eca58b018414a803d257b0efc04652b987be0f1c75252aba5560f4c1e08ea0a5573a1c1e38e8aa5270efc14a929318f64aaa958cef11ca54aa614a85190a0e22748e48444a5270f94778929325523a3a957ce932472391a955d2931ac64aa62de8ccca5270f6477883bf07b635bc03192bd19993bc62d89142852b0a547788f5b8b763332778c1d51c9537ee2de8dfa9cbf16dc72b4dfb9c96333637586e906fe3bc214ac1d503ae356c0ea81d91ca607241e892a9199a4a4c92485dd036a06c437586e90b7a0df480c83d10b8a075441c8f7f25aa12bc72f8e5b052a116c6fd8f5b1b654aa60ea8e42a54f1ba437385dd057e1b2a949c1d52526391a62ac6e90dce17743604c299852315460e82c71919450e37586e906fe450a949c1c910d14a3e20f838aa4731bac3729238a50f1bac3738854a473086491c45e58b3e179292ed25d1ac60f3c743525d87820f6c6b35257879a39aa368ce830da23b82928c6cf0daa39fa927c3cd07b23a1a924c6eb0dd20df42de859aa4773aa44768ea0a447491c23e8fcca443018401e81d70119485651c8619143106962d881e30432069216fc6d921dd08ee199836305be08ea909c3350a961e5a8a6c6e72299480e1918fa698930d3462451ff8db2180a8fcc2cb29793efe2d48fbea3eb0c9c8bf94110c8d479e8f383cf07c244728f3cf1d078e3c628d6d1ad223a0f4c88551ad87560f1c8d651e5881a11128eccfc908b644ba8e4c2171be946fe10b9250a35b443c1e0911ca32f4ee48a05193866e153c9a68d1696c315245b0932ca30b13846514eff9dfe0f047804b5b883e080c5ad517d8ab24c2a8bdc50b0af533166628a0f08ea2862662c47b08f233128b9cf39240536662a48d989f7f3efc1c7516d8d621e126d8c3231b61451e29b92210af544ce4b6923b02e1436e1aa8710a1b317441da435f866e0d7a413c30d05a2209a864c61d25bd42fe18681eea1670c5c0b242918a620a42434c05510d12b9e0e78ae69c6b00a471a5083867647d27e3c6d721913a7e0fc8e9e9f7b0c14027861705e608b27d2c3111f49294e0ae8a5297ab0cdc199833117a90c7618e86f29f5f0c6c0b34fa9827e49e2687c5490a962962668cd0f19ae13546684d0f89b613846874fa5a44e059a545c11115153e7e2a4854b0a8a2b427c6c5b907513e1606493f09e8720ac2b54f39802a003405b4c6598ca15aa778c5df0b35292621e8a489dd31e042644ee783f61852596cb2d1632135458d4b2d89c2136c5964ee386221e5a76bc31b02c92d865b088789b3336642b54eab8a924cb2753c549066e1e5a74ac32704524f641164e91866e0ef2594c5250a46) (ReplayFast.packedGroup 6 0x2fd258ed1ab278d2c5e1be83830a6a3dbc256488d87020df44469378952b127c9f6493586fa3a6c74e856f231523761c0837d0a7651e4446c4410c2e371242ac37f06fa0f841e79106907b0fe430147f99e4a0f5493847f78c12183412c47c38ba64a52377c05300524e6a31cc48b27d24c2a319c25d2405105e36b85b30df243ba16dd31f09590b5e0e690a6852b433c0e690a8821f00dc1c640bb8bb620c2058c04b01224f7c9c94091812202c416b810f093202ea087c2d701620244924810f0ba63ada087c2d701620244924810f0bb23af2087c0b105ae393c05882d7052a1e8c6f182db01221ddc1408df503fe4a4c8e4889d1b363aec016859f1c3e20ec42088450eea47ec931810f0156001407b80771c0e05546b542db81620b5c04892491ce21b4c36a8ebf0b9e3ada16bc29501221ddc2de86e90dca18cc16d86cd0cf6105c16b81250bd5105e04882db24920fcc42a809107e60b6c366863305ae105a16dc091111a18e41f382da8c730244218863885b722343fc87f70f8618cc14a80910eee1e8c05892490b7e37d40ff85bd06fa4a4c37586e905ea143c37286e70606145446e8fcd1486105437782db1cf207442cf9019107a35da16dc281166224d454a8b351672149c16d4a9589aa28b607089a4926b2cec26a8b428ddf1ab426442db8a9215ac6ba882b05b645a43ab86ef107e486a46ec2810dca1b9c24c86710722237459f8b4b16922ca42a488e78ad623866ec882a91bb07446a98d670e8217746bc488d8ff21fdc3e18633052a02443bb9293248e19c458f82d728c51fe604883f524411fde319829501221ddc3d192491bea0c1c37482f50dca1b9c18187f7248e3f3452183f3086610c411685dd25f61b7a3fbc29501221ddc33886330122492416b85d31d991f0e04892490fee1f0c2e98e748fef0a5404892490b7e012c94983f518f602349238e6b00be12647c48dfe8f8702442de87c3199a39aa3e1c2950f4602446ed8d5f004e16f41be92930dd61ba402a888d1cfe42643e187f90fee12643b188411f9a01ec2188e792032387c73e488d812217749244633852a02443bb87a324924a4c91184990ce218cc3f683f507e60f9c31c88dd111a357c73580550f86177473f488d89321594140888d11c2354c6b38d730e8213cc6bc88190baa210470f8d7691c307445a2488d9ade3a9402a888d0bba3b2246ec295252602443bb92230ce218cc3f683f3249221542bc841690ab39d42ee92508c6711f42bc812519ba17ae74184178daa3b3216bc6e50dce1cb210cd21d1bfd02ee7e692a91c9d02c604892490bba02ec10c829501221ddc058867124924a4c287851524a2177c2648cd5072233d42368a2c817712bc16b80bb01220ffe1f5920885af02ec16b84b30962055470a42d79d5e12d40aa8e04843302442de84691f9a4aa4375837d0dd2406472d80910b7a02ec7ea84691f9a4aa410c40b1817602c4048829505ae0fdc762889d1ca50b5e2348091052a1ddc92392d50ce2180c72941258ce2180a05dc125017637ec0484125817602c404885bd052a22746668ea8817702c4234809124920a541d580bb25aa2274092844f1da104962e6840281770eac23480912492174c2019473052a4a4c58e40b1816202ec6ad80b105ae392c14a80911bea185c18382f5016208b4319829501221ddc025837d0606145409242d7852a02441f58c7a824b017404a902f23e6502c6508102816302ec234809124924b5405883f71de217346b3844f1aed02c6048846925523f3414a87770a1e141c37286e7016215ec1b880df8ce21cba058c29501221ddc23492a91f9a19c4048846925523d6c92486e50dce1cb405885d501be44ec69b40df8da23b3205dc07108d20244924812501be4ac416b840301750b5e2e68e5b0433113c72540df812211a496a92490b7a143c28386e50dce037c77885cd0bde02c446e857a81bf01c406f412580e211a404885bd0bc202ec06fcccd080502ee0489293052a4b54a398b1c81631b9c372872d1dba113c759409181623bc40488071024a11a420282a48163049423492e501be02c442a8ea88163037c74380b11d4a0494234809100e20ffc9729293052a106458b81d11cd502c604880df1d0e00ac038812508d24b9494986eb0dd216c40588ea90b4a10641c587e9108e02ec0ff92631d5a17342cd83fd126902ee2d882950dd61ba495a801305ad02c6092846925ca18e2048c0df01223bc4725809101be3bc46b3845903fe3a1c2d8812508d24b94949829504323a347548d970b4a106434887e9108e1bac37492631d5a17344a5859a8123049423480df052a3d6c6b38ea5007a02c46cb85eb01be2384754803d00ba02446df40b191ce00f4092846925ca0a5410b80bb0bd5024609280df1d0e106414a86e700623c9407280910fd2105c058845303fe51b475648e781be392a470c0df024a11a497288558432392a41ece1f107a498a092c0df11c2049442a8a951d4a239c6b74a959de2359c1fc922090ab049447080df1eb63a942e98a95052a1ba437585b10b36037c7438e4b237e42247468dbf1b2e107c0718896824b037c09288551d0e33069438e9690ab04944708cc110aa037c6618eac90ab1bac37388e710aa35da660c12501be330475680df19874c847254cc1824a4a1c73e81d106fe))) (q (ReplayFast.packedGroup 6 0x25a46cb8527111a215244bc34b11e521fe05f8277003200746d5875490ab15ac414915d10de02fc13b8019003a03643aa887f10aa23fc42888d890ab2d0495088b28a53152429447458e3a1d12388c37120ea3c140e590aa8c5f0dc40f4459983a2073477d458d8b1a166446f4597929e138c26a8960817f02fc234818312d205fc45144598a4e15aa1e2c7bb23c50e061a58710817f0e0405f437d878a447205fc94b06fa0dfc1fd8897113e02fc36e8854817f225c44f837d06fe0ff422c82310b2e16343178727017d22be10190d0817f004c1be801d225a02fc45788ef1ead21562cb858d0c5e21526ddc0ab1e7d215642a912c9b67476488e48978306225c4b44a75868218ec0668a749b5705fc06c48ef840623ba6bbc3071aed366e03e896891eb453c68b485590aa25ca451c8a3119a23d406588649aef02441144955a6be4d7213bc5970b26190c03e827712aa25ca13bc2771aee01f46cd4da5a6d637f26cdc185090614fc49742778ae625cc03e89691b3609dc38e812d11ea4dbc4514d9b80fa120c6bb4d978a92152c46c4d9181220c1c17a825d045135de03e896904ee255c67ac89f129523ce192871d06e5227e1bf837d113d0e062cb858d07020df44798441088614fc316489f87fa164c2c6837f06fa227c1fd4ce9866a2f72177c2c3061a0bbc7404b4586420dca4afc52719d1255e5a2857312be25cc334895699d30c4490943d187a23c3a661c3310f892d26199836296730cac8a949798abe0dfc1c1897896530b2c1b2499788d615aa4bcc13f132d24be0ad892e92ef0d5c9aa4959819a21924a6c791232a4dc24a1c57311a91fce04887f2927f0d3c734492f8dce4a2248ec37f07062c7a3d9c1ed019e1eca487c2d106c9242e139835128f923a639a80ea855f09b4163868f055d237e33e88db86fa0e0c45fc53d095922be887841f1ead22a62318b2b0f05221e0908ce8894b032419f84a490ff21fc4288886911b11cc45147a5859e0d92294c4790ad51156497852912b2138c4bc84d512c62d144be83370a921b8c1bf8fa9123a15b44a18b2911d20b24290837d062252f43eb87d910de465438491410936127c40e845521c114a6294867112f118e63438eaa8a530dfc1be84dd12c6046c31c8139027e048446a891d062244fc8af91f883a71e34294407d9146074c03e894b07f2048c0e9894b08fa15e400c87a5111a1dcc6e6488d8dca2d223d2c6e5002640c45a441d38702048c29c837d03a6110400e8013121618a405b41d38b26048c372807d0b1a0dfc1be81d30e4a17f42ff83fd03ce2ce400c8013206201fa0e9c56d127e048c440807d0a7215ec2c6837f06fa0ff403885e10b26060c04585ff0d9a19ac44681d312560b3c48741d38aba074c3d2915d12ee228c5a088cc911b165c2c6859911bd220629c855b0e3615ea41bc25d23a9048e2b6888d12e501f61be837f12960fec2ba8579080211f42b685970b1a006400e82e511521b945a4815b05e620dc03f91530c5e01f409181ff0116220445793b702b60df405588bf1b72236c6d548a986fa0dfc4a583fb08fa100400e82e50ae6253445480ab0af236946d38b48929715b449f49358ae6250a45fc0cb117d21564a5861911e9171e2ac84ca8adb15b41e389350b8e35dc1be83bf10aa365c85b456d877e364449a837d06fe3a14743856d126a21541df85930b1a4a2c6bb4935877e164c2c6837f07820f641e985c719ea330a2e3c5c71269365e2c9858d2521364642a83bf0032004c046885506fe0df46c8910b07b2077c8904d9186fa0f041e681df222135de1bf837d1aee44241ef91069aef0f341e3910c9ad715642bd4d658dae03022b6c56d090935861e783e507b644226adc55f0a39354e1e083cd1e2131ee01b8fbe968b157c5a24855877e2154242837d06fe497442a8c7b07820f3c6b08b489a9b0f6478b4c7b90aa0df41bf925d18f635945a44c7b90aa0df41bf925d275e2d261c08383169131962a5833b18c9242e29b93788ae722342e389548adb0e041c1856d0ae614722e3c90b06fe0df46a68c7b0b8e15e41e08eb09a9b242c1bf837d255615e41e08eb298f70dfc1c0837d07062ce48d68b498aea15bc28e490b86fe0e041be8383121611a48d685770ae24aac2e3851c92ab0df41bf8955169231ec4468cf507a621541ef910903ce42d267ac85506fe0df488383d9222e079c8614c7b911a21541be83c707820f3488681e7216d215642a837f06fa31ea66ac3dd28352d264468b490026006495e4cc38c02445a5a4c955111a0dfc1be8b4918f72fd478683c71e1d2fd61e983c11e292d264aa888d10ab0f6c42a4b1d963a25b25a1c32304c22fb258bc18903161d0a4aac88d126b0efc242449d893a2072446c935152a255458b888d16852d161bf8383277d2236446853312a12ca61bf837d0bf6022c2004935911a14cc49a89518a8e239a49ac88d1686242e48585790aea24d2485c37d221e3a2c7448b38911b223449f48dd866e0d8244fc08b0bfd22362348b291216223429b889f18fe23744a8490b9216252a5a1c5970b2616342cc9298921711b4451489f913e03844854b398ae215dc8c54b2988d22ca444b88dd166b257c4abc4d512a9253e4a784dd12ad2ca6234837d06fe0ff444b888d0a0205549c3489788e611ac44b4b1f8ac2) (q (ReplayFast.packedGroup 6 0x14546b38e3322320a0441d86991ed6043c6fc876909321a0c31a85b30dae35cc2648d790c3212c466b4691839a1a44360474190764e9c75786d710e11b069598b188d23073495986d50b4638cc88c828110761a64087849902ae1a44a698dd68d231ba43728d830d061a442d98dea8bcb024428c850f0a0e14547108e25241a1b542e285e504621d046ab86c11c391d060e888688d83168404894d30ff236222f2c0910dca1b9c3608e1c821300a4084925707b233342dc8e6682130f9408483cd07be0f643a085e50eae333491d924e8eaf16e42d98e928e830f641e68741199a16e4660474180261bac374924f1d5a16e480c45e58daa0f3404885c1054a493c7149229039a37842f288491ee104261e683d91ace04246b146f7858652f217ec5d30c0100a617e80288c5b16ac31646ef812238746c682031cad1b466738c2d18fe334a2bfc5d303be505a1e4c0911c720a246f840299ca600ec37b8013012238c46b78e750dd61ba437286e70052382c1e486ef0eba1a643608eb70da2333480c857e8da3024471885b90b663a3ca3d8ec4879335bc36883e11d6d00a66b78029199a0f241ed8740879339d41e487418b723a3a1e4c0911c62072c95981511bcd00a60488e311ade00a473a81cb0dca3a9402a83c900f61d743ad86991ed63dfc3a08e8f0b52490c0c98499050218d436b85cb1d911d0600980911c6239d437586e905ea1b9418192290b720a7c6f3859b0cfa1a0c14485dd0d9a12643a08ec887931b9437386c107911bde0488e311cea00ec17a83030da23adc0ab8155053e379c14482a51c16143c28a92b91d4a132c2598c268da31b9437386c18af24bea2f5c055079e43f22cbc86f254115fe763844f1d490f2e030885b048e1dfa1e4c3c91d6e35bc1e58ea488934b9c5f3438f8dd21b9c16cc5cf0d8104262dc8ccc8077024471e82fd1d9a0b64084803b1afa0a945738eb285fb004c37586e90891042674186cd0bd604243698ee085b315fc2f5803b1afa15fc766838f1d6633340488e3d1d06072c15085b91d3a0f746f684af05fa1b943738303027e386416086ef0d621d7c6728ce30eae212c16c84f10b1b14946ba457f871e3acc2d68ccc871f004c37586e9071e3b34224c5d328d10e3e1d580911c7a00ec6be86e90a1e0bf437383030a2a0e3c1608ae70d9a21c21c7c0911c7a00ec6be82bf0da22b9a01dc03b1cc5042637486e728bd00ee2bf84491d06024471e82f50dca0c0ca69806103b607846d392ad004600ec74e8df3053e16a408482890f422c0c4cc80ab0dee2a541c7457f88923a0c0488e3d060e146417a8507060607242c694671be60a7c14494d300c215fc6d392ad1db208bc2238b5b1d3915ce2c386c088933a0c04884490b2e519c76685731dc2170c42a457380263b0437586e929a6159c2ee859b1b4e15cc76e85b50b82389c74e4855812238f42d186d50bd220ec7b58f7102ae37ca2cbc44929a615fc2b944499d8211241e98e9c88933b042cb81e7007e0f1c2248eb28b2f0f7c766458d812238f47419467039635f401d89368ae73b6476080911c7a0c1c28c82f50a0e11146d3822f083a080c5c3456d88e60d9a22ac3350622149c1c1d3b902cd0dfe1db915f04090bc6009822d045202545c2428380260d34139884d27de057c7de8b2f0372008213bc34b294d048e17f82f1053d01f600985b710850076009873900fd004e03e89690246255c13b837f0706004c46884dd09c6231c461855f0996250c0a888da802701f44b4812312ae0a0c2cb854b003a149c2b98013020a45048ca882b0ad611a467a401380fa25a409189570026163446d8454850701f44b4854b0246255c00e837f070625e42af84cb024244fc8ae87d710520a0c44f8469115a15aa141c56d00fa25a40918957003a25045948914824701f44b48277003a0dfc6cb8283111a048c46a856d128222ec271885512721e0c46e858d020a450246ec123023615b446d893491b34a848ac885091ab2354091888d00fa25a426d84dd1281235603e89690246223449e84e712c1233616a8364824701f44b48527024522b603e852712d1048e03e8969003a0a0c13b8d97119a11a42b5882922ba21bc091801d00fa25a414182771b2e2334234856b105221bc75588330fc2457444688ad227e12d44b086d3003d22b6446828304ee22b2466c88d113d22b64688689118d223644687d7003a221c141488d80fa25a400e857306fe0a0c4378eab0d0e4574456913f0242133c44684b512c522b64568277003a01f44b4828310de45746cb8122915b01f44b482770ae62354446c66916690a0e456801d04ee236419a807d12d2365c46642779b3622342b2827702b60074188857311be237447786e50a7a236c8c58677020a1584484914122921f7c141896491bb15cc46e88ef923a258a46fc57309ba25cc46ec01d111a159413b857311ba0cdc18888db020a465a46ec97d0cd225ea466c01d11670c4429388a388e61e5a446c18112d2247459a4887866e2f7243fc735025909de4b4801304ee030449789570a7a1cda42ad15d10de44fc443932c8b27156c387412386fe4cb434384cf024244fc46640bf8b421fe200fc31111b90076009892a80330d1496e4013817e164c00f8019002600740bf887f038e41cc1a286f110aa1c7409148558306) (ReplayFast.packedGroup 6 0x15349fe47af8f5e04b25a6c33116f91d061aa94ae8b0b1b9c2c242098b560822183c3070e812d2e2af810103f223fa59dc55f11fe1c4a59bc55f064a0d2c59ac71d12121d12599c34b0e424d52111c71b0445086e372821a965f0d54184428d858609b4146495f86220cd42a5895f06c603948b04b1b86223a9a58cc311021a465a584c311232d22ce19b88b296070c444514afd905a15b2573c3171ae12b5e2ad8714959f0cd46554a9591de03248cc44c186220cd497042e385d6465417184c094fb14b48a54a518e3e4d52524c3112761291e9fb8ce8945b3ddc1258d48934704145f9499b85860c4c76786f2933314946de497d8a921c224bdc525159d25e63ef87d50ad9007e471801e92e741ec4b4c6d320d9259616390b092c70e94256496185860d924a0c47d0af521e619a830d162120ee2af8a7c85670a241598f708ecb1cd48a947238db617fa357cc5b06c901d639e80748d2b1ae446d468f85861a52180c5d125350a0e2378a0e822b48544dd41098eca3ef4084834727de07c41908301165e1c041b98115053e065c10a86af00c201bc1418fc71cba3564715884d10761c8c39082a9145a199459b8b090d1e1354599483b82b620ec52c8b0b16763a043478791169637643938b4c909b144428b84c890773f1c288851702b620ec52386970992294241dc6370a22145c34f933d024221e426991571076384c5a0899a90772d044d1476582120d1c8bf8d35068e0c841b98115128207c490385b30212255c3b2884d02fe40ba3b2c0950b661be40f886090eca2b5441d49578d2209624a7c6290e5925061a3810922fe0c840f88293044d21360338754822b07c40848321068e04549d28fbd061104560f88115053a455208ac1090c2e013c42681150b0e189c4a0893d0389252e6b08bf5128f354c7864941822a16ac0ab8e448e231c444a081cd2945250677b86ef83a241b208ac3470212185c02781f10642481c02093ef0d221c02084c34706420dcc18186e50dd20c1c375809100120a7c0848d77044e16cc08a867b14921b74315843715ad0456190830301220a7c1a383070212089c5978d770b661bac37481150b361c02084c18306420c0c048829f0dd60c1c37486e50dce0d1c1b986ef021209642cd866f0e591bbe181832101220a7c37586e50dce0d1c1b9872d1ba652c433786ef12821bac374894383620f224a0c1050dca25040ab947292834fb4578493d802a003405c493983ae505a49bc333123124d619a93b11f0922a64548d70925f3f442598fe887af0cd4188915083f307e486440ed881211b43b787ff23d203b4210845f00e20e141eb492b8b5a47c248ecb41122b1d442b6490987961c4a0a1c4930286133247fc6b90d660f22479d14f003d23be2a58f8491bf0c4c966407d83e2468c03e822691bb0c44963801e91b7157c38742238ab614e438983cb0e2908461088223061123560438083004123462808b9689df019c2774013812a010400948c78656196c33391531187187c1e443cb8baa454c30483ca91771aac6e748ad8c12175c1e4489f8d561b7a446c31319fd21c64b68d9d1b0121a618186e505ea024414f868290b7156425340f98c1602642094013802603e242ac013189121260098cb69087004c965478780261e1a41dc013173d20e60098ca0906b004c4a347af80261eba0a0c0130281205e009940a850b004c14247f980263962154c01305511e860098f588eff004c982475d802645323abc01324d11d0600993068e7b004c76d4739802649b2380c0131b0d1b060098d508d5f004c39c46918026210a30cc0130d5d052600981488bd3004c8fb45e580264dda2e5c013263516fe0098e108b47004c811459b80264062283c0131069116e00987008797004c39e43c98026166a010c013004108663ac858f082507562af86a90e1d073e39680ea8327018c77c410f83aa4e4a084c04121ed00ee01f83a28053097c3994009801200ec01480130dd61ba42dc8ccd203204240488e6b039a38a2084c0910212388473e81cf1c86357c1e5845b1b6d042604881cd03a238dc70e8d570796116c6d74009854a00ec08486eb0012064c00985150a3202442878507241a043c37586e90dce132458d8cd90b7240642cd8e37036218ec5f241938bba20c2087c091095e12c42598e39254e37da004c0130052186401d810901221bac37482f50a1e1b9c18185150b4616e4914859b053e16fc2ee85e9099220ec7b5800915fa30b46138193036a00cc60a86971be1002600980290b46186408486e90dd600ec2dc859b0b7e17a441f884b10723dfc41d8f6b0dca024418182f524520a7c34184990a2a143c2ee84c90dce043c10c85cb0962000458d8cd919ae13a400481b10a4a0c745f2859710c1086673582891bc1043e1e48e7e80770424014803b054a17942d18619021e399c74381cd0b8a446441d883910823dac7bf91fb1ee2487471a8ddd1c06054c6b1410f8c32168c0878e6b0b8a08640e78d5f0bc6171441d88390d323dfc410921d1bb6054c6ff42198b8a168c4349119102e357c41c8ddb02a63dfc10c46198dd2143c37385150d9a21c4928410f8b461ba428786e70a2a1b540e686910d8221a43a080370b461ba437286991ed6043c6fc87690326126414086830b663aa430c8cde8d83168c374850f0dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116e33b890285cf13fc0b5845b030a1c1c59982e711491c1e14282e7115513fe4b384ff05ce376a27fc66912de257426e896685cf259c293847305cd0a164b3852706f60de42a4937f10e61e44415856b16461c1c488853d050a221c4b3852706f60de427f878d26fe20ac445817f0cee233c45a84e7216622e408293d5117a14a443e488b850a221c445817f119d222e443896709ba22260bf88c48e0f0a1444389670a92149c1bd837926fe20ac2b5879110e605fc5918ddc850b222c44389670a92149c1bd837926fe20ac2b586e302fe222414288c10686223444784e111310a16443891102fe0a14445837b06f2259c9bf88730a921a1c6ef87071bae0cf445b4285910e1c9c445896706f60de427f878d26fe20ac36f866b0bde0a14482852911412226443891102fe1c9c4b3837b06f24dfc3c88317063619ac45a88eb299a2e1c4444905920a44144a2491186f20dec4b385270a921b8c453c7d110d642544b8488b92ce1524293837b06f21b8c3e8886b0cd2222c84a891111a60d0c453491182fe221a453c9670a4e15241bd837926fe20ac2b586e3111a229a445c669062e0c7c3388910910f259c293837b06f24dfc41588870ada222a443c96706f60de49bf87d9110d22964b3889909c6229227fc9670a4e0dec1bc86e30a9213fa6f7d1a1048a01a46a4495389aa254a351c6ad0d460f2248dc37b06f2246a137c6e70e2a2554176826f0a3a182c8a942eb84da0b1c1754deb8916158c266483b827220ea0bec73701d505262b0814902f90a368c6828c8a0b14143eb48c19182138445c4de991fe2cec46d83550f39378e38583ca9bbb37744604de19a9236bc034809d0efe036a6eec4e3119d376e44d84d51131375e46284d5118136de4cb88bc95af2b5c384496788b6259a64fc357161923de2a3845e8a0b068c0d6826885cf0dec1bb837911ee032c2aa82e70a092c8e99e8ad788a6533222dc45b1bad293620683c8923725b4299908091af05fc46b445b88b6246c447845b123606040b688b892370604465891b1141252631b86870b2524c62ac9210925b17a4010839d0959248e25a8dde923711c448d491f8e4a04b248dc33511ed23f62ed85a691ef032c47e4889911223dc06488b4874316e41d048f185f60bcc11148e586aa088a45bc6b1116d22568d282d1164522161cc937c9107052c35e87a8909f09cc917481f84e6383a22dc18108b6232a402c391109d11761658ab488b7207c472845d100a220c234847d11e2116c48f8555019623f41738ddc9107207c472845d110224c2402c88b08b622aa22ec81f06ee0de447888810e3611a423e891b019622542aa8db7110a0d5456b82230c6e0cac22e8883193e201248dc33511fb0ddc1bc8555162a05ca478c97511cb228440f88f10e4a1ca41a180cb125225bc46c8f871c1223f48ae868b0fae246c0d688cd11c923c66ed855706ee0de4478846908fa24b444a48f1914223c42ab83430dc63e1c3c8852d0f9d23c640f8949025a228429c857b0ab2143428583430306293447889231bd23e1a526c391296e29340ab8f3926e52526450855706860ddc1bc80cb1f0e1e548f4894908bd376e6ed88a09bbb0dec1bc8531103a1e0ca1989289bb7032c2ab86e3299a1e4429887ce925b032c22f880b0f325332210d2ef0841207e496881f1bad250629b89409263060c4984dd7830624a24a4c94908da22826e9c6bd099d24b62aa892c9b9f05cc8ae87d719d122361bd837909fe1e643c6817301ca059a40fc53306f60de4370855509fe1f8444645058a0a207a6e2c55b0e3e15ea496c183114e24b41888ea29b7f0d441114db78aaa033c1bb837908d2117c405879910a136be2b0930a9b570c8480d4da7819a032c53f4d9d8bb6064a6cdca69242d365e15488549b1b1dfc0be4d8981c227fa53ac46b143913de6b984f714e9361e2948d83a3d62b9a3e7c37906f61f3a427c53b27da4254082886b22f2213a6bec61d079135e612b809527c935de19b83130a4a0d8436991a71d552b1e2b585490a962b8c2718ac69ae70d04239863b077935be19987968a53148c2944b3586960c9429f8b349ad712d4258903886df1ddc3389246808f011c1b74d678e3e164a6b1d039096240fa41ec6d91079357e2e786db0bf91ece31d87b29ab312c48664d57861a3a9a6a9c559234135463548f7699ff0ca4340495585f6144438a43dda6ba255489483dd1e39165e199852712f20d8a1dbc3b70b2e1f5a67ac5250ad9339e1938c1895af0d5456b4cdf86a6086a66cc48b242245b42654cd79ae2342a66ac7851dd10a16393832505091c3e98e93490e1d0aee030803d0b761fca15ac2bb056a0c22669c6f90f35333613c9344998301bc5cf46a58d4a09ec16042218442083c91a4cb781ee0a9c0954ca1866e15243de4c5b84561ddc2214c498abe1aa438c83550e2530b608688dc97eb157c5fa4c278ef2523a457c8af1e7d2d361868b4c92b311cc4ac48698dd221a2108c0910421043e048810e983f0f3c6a94c1587aa33525fac13f183d2fce048946692ff02444bf4be5812238ba5cfc09124152e5e29a8d6a828715840a14b8786460da241ec1e710790b7e2d682de860f0be418348bb81224ada216c71f117503e621680f8970b0bd46bb4b7d8c423b4a5adc0911c3909be372826e8a9b) (q (ReplayFast.packedGroup 6 0x285a5e1c8d9139d27564f98ad913a92eae1528fa890470cdc414917110650dde4f589ed13aa0ddc4114b0f91aa0562568ca3f09c628a2564c503257d2ace4c684e313212a4e17f8e508c43189c31083c8951320c4200495392a6008253dc5250a42289a53cc1f104b6089a524cbf712eb138c60644498c92112489749718122514a1e8d361182a0f44883496f8bde17d41e4496786a636324afd38316f9254e2d1920e91f31ac432b47bb827a1eea460c6250d01229613c821a90fb4c749a482768f7704cc0104161844e08ac2d59014818f28ac2b2800b120604b443e8889018e097481e4109862e0c62063c0c50aca002c5158903025a21f424188c0818b05fc444400b920622243948d270016240c4448a2b0e4e1c74062852706e205fc5d38d3315964d9c3c181a303da2ffa062c0c5068e149c1b8817f174e34cc63b8acb063620349b340c58a4e2e9c9b3878312be05fc565400b92062224393871d0e5228ac1b58371001607c4084817f018a30f45648d2d1a521eec0b0878318ea2b9c0d687dd19e1031608481f10e4e1c7439480c5018e21ce0d687dc818f149c7cf887d0ad620a44159195018e068c5448d871565031e67b8ae7188103165658d33187e34bc0b08c76801722241b889030e4e1c743948a2b02fe349c7cf89670a4e21cc56582a1114a149c414882b22ba46544a988ef018e031447c8c0317862bac85980f70256042c00548739a4e3e7c439895f10522296452856a92cf349c4b2c6771a5e138c686495fa2ba21bc4778c01180644e45e6412382464c324aec1970df208aa439c6c5159a2a4c43989651511230651588c101ba3f224a9c8ef299a300a43ec87d1a4d22962398d26911328ac656888915960cd452488a485c70b441718dc6928b11f41c883fc924b06ec3ab488983022222360c6670d8122a606688a892032df41e44529a3d614a2445c6c121b522266938a2b111632b4239852706222222445ca2b111632b44a289251201251622a8aca924b07c4481832b0a4e0d543728a2b02b62514184856d10564654a198cf30c52194c29381f11c9245040518105234608bc12d85bb05261ddc340892526c5251638c86670182244c6ca49298b7608ba445ca2b08e632b4188852711152496a1294b68c7b001c31e491b861e460a353c7190cce231c32d82a90d4e436a005d1c10015245e19b8527229524561a68273246a0b02489c6a10551230e31288c291c7238c59449118bba1b2a486d1b104fd241618b816692071f7c6984895a32a20ac2b647df8fbe060c44a48eb8b724d62469c93d205d201e4038c6c914f46c447d48958fbe28ac0c08cad06262b2c19a88a68fbf28ac46988eb0fbe50b456447df91d6234c3ef8895282a34b244aca2b01c230f444a94051a520cc44298c7492034dbc5d348eb9456236e29288d791c215b2429c1ad175d1f7e69388d30fbe0ccc5ff47df94560c4c1b188530fbd234e6568d27145611cc0bf88d30a962b2a469c52511cd233e18f84d0910f3e9c44348b99172265a429c7d519e91d462b68751292d1d1e292856b10a61d1a465c47b26d9231648a88ee9183032c53d48bd826e242a439c87315a122e64159195257522de2a58a7911dd22d612590d69143228453348ad8aa6109a455c6e91ec1229e1b187d722ba22967c38aca90e31cf46ca47cf8f9e49da0f7c1ef10e118f60f7863c8e9707bc3a5400b83de002a254c1ef095122865a08baa9137155406588a8913314dc23e8dc4911f45146c0488d87f6176c803488b97fe151c6b748899d4e34ca443c82b19e904eea08813b179e09fa43ec47919e51ec623984f688ab257c22a41ed8686081406481ed0f6121ce566868b15251f462a4846b08122144067863b161d1f3e00884968ef33e2c0964707866e0c3c8b7469588d618ec74844ff863e3a9a1bdd33f06c50de6430899886ef214c4cb42e784ba0422142c79110e6377c575868702420062137c39526e507be4b3826f09ba0ddc0f780c305ce226a0f7c37712ce09bc26e8285124a0c4438381ef0a4e352409b889b122e0dec2b6437791421c1c0f78c9f01860b9e4b3837706f20b9a137c26f12dd0f2e2ed8dee86f71de48fc426f8e0e07bc137835712ce0ddc1bc8b0d01862284173c473239509be137896712a62572137c26f0cd225c2137c9670a8e1b844b3852706f60de413741ef83de232a142c2e703de05fc469828512ce0f2c59986691bad0f2e17381ef02fe234c1428967119e377426e853d166e2312173c6e1050a07bc4b3852705ce05fc5998ddd119e122c27388b90a8e246c3e78105105652dc6db42e785ce07bc44442e78dc2259c293837b06f21514137428583de0a1446b426f8fa221ac84a41ef84de1b840f7897084df07bc4b3854b0a4e0dec1bc88a683df13fc173848b0a7a07bc383855f08b616cc43e86610796236c34a826e87970f2c45684c890fb157c17682f30e2a4e0c59d445b8abe122c29e86e522a619cc17682f316764e0438a41ef850a25d443e833509fe0b9c22d8887111a45743eb81ef23f22fd4445488d92ce149c44384ff0abe0cd4173848b0a7a44fc0909211261622340f787d9232a059408284ad1b3a0562446c6771219222e33b8900910f1c644b7487d89fe0b9c29e8707166e24a2383c28512e9116e1428311062e116c38e86771225) (ReplayFast.packedGroup 6 0x151c23985270ada20a4415915d1656465488288c1116a032ca4b8ca90f9631642af81210d3903c6417814b04820efc2b2856108e6151c4f68527062e15b4414882b105a2cac8ca87b722d21dbc8599105184a059c0858107194a248405180a5234a04e4653832b0c5221fc64f80c30d3a316413682c70516063472681c901e127b60a5882f0a4e0c5c2b6882b232a45a48599105184a059c08280a315221bcc65348f7818623dc6d740f18c7a03c2417c14b1841127629385471ae202ac204829105c21274417414b88e615940a581848c730aa45a5414b93da0904293856d105220ac419886f232a1f84a199141020a2b5424594b902962a1c48786391a112a1e293856d10661f844f6882910de20ac8ca943315aa09048a081052972052c4b08883121e31a20a5c561186a2ca460b814b11062a1c9084ad58a4e15b44159195286620cc3f089ed0aca2c6c8828bc115aa21fc6778ad919d92b568ca910522d2149c5eb8ad5234a34925ebd195220a37646904bc18a4e15b441987e112c220ac8ca9105027220a459585470ac2327c061869d121e31c258dc9ed1896138c61c469d8d7a1a741354ad58a92363c56c48f7875623da4f6c47313d918e631c918693db15944f6818495473dbca5c49ed93da09042938ad50cd2151c2b68829105620cc59591950fc22a8ca198e49228244144b08c63014604145484ad58a4e15b44158833232a1f84a19914112c2041456a848b29724e146ec8c6a95ab149c2b6882b232a45a44148b2b0a8e27546ab8dbd08912a8e358834f14d2052c9c2927901864da424883ab07624ed4333846511860f2417f86370c2927b62b281850a4e15b44159195286639248a080a3020a27b46198a91827219a4314812d0cce1b5c8c384cf02b23f54a1249ed8a4e15b4415919522820414a198829165621bc2b08547048204e44ea89ed09164844a5b8a878d0e3aac61b49ed8a4e15b4415919510661f8418889ed1d4e11224f6cd17189d275664f80c302721aa47bb869d899e18dc1d5846484830904293869d13f2275c23785470ad620ac6479195220a27f48b483170cd21bcc502469d84820a0c34e48fd88de276234ec5650d3a090447e89d51312139c4c849d5848223f42b08139144a122c6d792110f7e176c64f8a6923dd267e64f8a6913aa27da47ec2410a4e27844cf86690a8e15ac4158833232a1f84882896111fa26324cfc5270aca151c2b5882b10661f840c28961232a441447e848b270a25de6ec89f491fb27b409c82a524f123065519105150d09062b28241030922d648e8aa28f5302d44a946ad899a132409e885889ef1ea435688348893314c8828d2486c325ac0ac42418aca1214239824102720d843d48daf0916444c2ed87bf193e36dc58687350b160d4c78e85fd08920f94894436184822a442b2824106c213dc39a812d116a267c1a987bf161922d61958503092223048a947bf827215848c388fd099513de120836109ee327a368cc2906c913de19581390ac2056c62086b30d721af42d388c30996124c32b86810b762cbc829896b15a90d8623985650a4e0d8461d852716361b421b0c4850e6e04e42b08c9f06ae218c38986b9018237bc2b084cb0a0622d43239241037e0d842c4927722790d860df8361074646b2120c4730aca1214120848b1bba25dc09c91871b5e1ab46ce85a728461122120c565090a11cc1208bc1056204e45eb87bf09ed2f5e615812c89ef46145f584f717ad2f062938c1d1bee37cc2a4856b105613848b48c86848309041588473199204b43df8bc099bf07c466f4cc984820ac42398565090a04e43df8bc1185718a429f86d726d237e46aa47bf827215840ad81f106a62c3410d82a519923ea43df84ca9783149c5e08c2a85631c644bb42418aca121409c82b10ac235bc267824109961ab431085030a2610fc6fcc445016a192a6b7c1391bf225ac03181588563149c2b284850ac237dc39981391ade0d4c58680d51bf2332426586870926259c6fd86d10a9215b4158932c9bf7479c01f91ac9bf31d642c885870d0535be2b2873308e6149c2248bc189c22f046ab8d6e9bef1aa464f8f7725fa33260ba84ce9927435c7d080e71e0d323e50184e713f130be021903a984b2b9c859810d19252f2e64e8ae718492f066178dc31781267e293899f179630ae58d8bea979711ec61d436198520c445e583610fb246548b48dbd19922b9c6154c87a12a329a60ecc87183a31fc6474df39952309463f8cbe9bb7376c5144c5b816a13d462d4df1873210026f7c0c125fa327a6cec6d922520f641f2910f1b3a3c726eec83b1e75376e4f38c7f1481375e4f08d23944631fc51c4c3b9522139c2708c3b1aae348a6dbcc9f14d21b0a6c6c2ed05f208b4117819904cd332e0ae94909923099c86b4beb99222fac6e18cca9adf33bc6548dc317f934ce3548c4092a7254c05980209a5b491c992822e9a5311ac50c4cf7861a35ba67ac0d7248233c60fa822c98ef44ec2b54b2f8dce07c45974c758b0e162c2c4827f1ee92aa62a58aa89883133c61fcf7725fa352213ec27d268930f66d38f98846b183c11a4a938d661ae446185e51526504260ac14d028a0082601c19b0791300623c8c9697ff09fc2c881c48d2b1a544e64bc397fe138c5e14bff91b227225e6c9f309c627b250bca1b09c6))) (q (ReplayFast.packedGroup 6 0x117c34a864916fa06144ba87ae88bf008c500802308be127465e445f81e2159434a40ef80462804077845e8c4b158409c896688bf159439a899f01e103be46e845f0aca1cdc07882410a4e008c60086e706aa4fbc0f883270aca06149ce8c9f0c4a030c3bf8e95033e096c72680a301de270e3b78afc91bb03c422f87fd8ef6197c46e449d88e6149c2a4856b105220ac8ca87fd1ae62f6c24e8bd892430e5463e484981960334539445f8aca06149ce80f113861cd439b8c9f109219d4085845e909315944e180f1109215940788735030a327c9ce87370e6a117c35986b9124207d42f249c381e2159434a899f8cd61cca4cdc32723111d762358a088c4b157c30f86250eba23fc08049778a0639ea0a6c14d028a254a479c11b29711a761988333138511d65598bc315a10a2e208925484e307d41e440238aca0614138835301e22c340f8832702722a2c2b08967033e008c05a8247044d09c613880230d3a23cc2b280f10516061409c8561273a19245be8975144a266c265849108ea1afc31086bf0c922df44cf806712ed11d634385270d862b4423a8bcd16c20b2416584691352022c03b499f94d251aa4cdc2710aca03c4011828b0d3a23cc3248b7d12ea1cd4512812d273a06142ed83b312ee189c8f8497795160c9c4bb8179037e414c2d181a1240e0f224bbcb0d12a602d46c649758cde1a8a479c56501e20a2c0c2813901e22a2c1938565230e133c24887af0c922df451283b1285218841e481a10726414c3d494248f5f461c2488139099e19ac39986df0cde17441e487878c922df234ec56501e2008c0c2828b0d2a0d5c64f86e7273a117c35c869d025a03043d787868d3b1cdc3858b7d0bc9117e1ab86e70272117c62046958d3a0612011c565030a04e40788a8b0ac2008c245811b2422132c2ed869506a6259c586800f161e169a34ac0230d2a15940c281390ac2484434382710a4e34a45b08a3a8d2b15940788185193e04e42b092110916132c2ed8671064e1a540df88492076030443f826719e91a562d38c9e8c7351ac267447595a223cc755416b93d211d44f5412988d6287a03bc5db0b9e100a011c6390aca09c424186951a5215940c280f102722a2c2b08967022e008c0b58271095e25d4806905d144a03dc1df80871e3a014c094807692eb03c42b2818502722a2c2b08967022e0d4c5868327273a07c490387370e6a24844afc08702b1248609c87bf1882144c38586b9118618542f246958c7209c42938a1712421a5456849218aca0614078881f1fbd21260c2939d064e42ec39b873526ca327c22f86b30d72230c0df903b0cea2a4c42482931ca9117e09c832708be3dda31cc56501e2061409c8a8b0ac218e40f8835312ce2c3408b8c0b048e4c2231cc56501e218e4138852714321a5451d46398cbe06143548c9f1eee18e446ec66f0551042e385810a905f122c264806d24210a2e29d848b105e0612138c28b04e223062b2818501e214ec245882f82b615844af848b023604e48c391e1017636ba3c3cc9f1b2a03045e781bf0f0d09c62b2882f051609c40c280f10aca11cc45ac3530906353c0ad848b0272461c5868daf01aa176c43f92c884e315940c2882f0516122c078856504e21cd423984830272461c6d78883992221fe9c7808b222509c614580f10cee159464f882f01e20c9c39b8d9501821ae40df92410c8e40ec0fa827119e920be145867101e10a2e2b2828b030920b619b833115390a2e23985270ada20b43b7828b029603c2145c87f0622149c2b688330fc22d24415919528661594145873517de04b44ba8882851721fc18885270ada20cc3f0882b232a45040828e49014650cc0788565103e20bc145862916920d8c1988bd31caa23340cb8af285170a2c8fc8c6690ff149c2b688330fc20c44078884f10fe149c2b688291656151c23989d491072fec5fe8d7717f121fe5ea8362905f0d5c373815b0e6e365406086b901ae1ebe8fa858923b51d262e884ce8d3b327c31cc6a91eee0d5c373815b064e04e4699845f899e50a42eb91f524820a4c829428b96922fc2120c6750cc618e20a5c353151604e4586877f0186045ca44815882172df447f40f181e228042b281850482052c24580f10aca042c29e828b0ef2117c4159195228204149be8139163e0fac0ac445f8a8e149c4cb8a188217042c0a5848b01e2149c120869d0f5e20a44158833165646543f0914112c2267c08280c329722c7c1d5845f0e92287222fc547081211ac22f47af8a8e265c51c8749861a2a8c50d82d113363cac4f583371106287a34ec10b0482052c24580f10a4e4e1434e882b10661f844b089768d3b28e42a3899715462862145c6e50296122c0ad85610a7a147420380f1193e030c58f918707561ebc69491ca829703c49c58565030a052c15880f10216149c5119105021a1e0c8ca886f0fb2258451d89f111ba4a8416789cd035a269a0a5c0f11a46042e4f080f18482052c41780f10216149c2b68829105645748ca8ae721660414a5c8aa1123a525c64e8bf518ad059e08294b882170904078848b105e052c0ad856108e6151c293856d105220ac4378b2b232a45a457390b3020a52e458f91870756176c08591a519361b9429e851d080e19848e580c31b6d042e8c38687270a275462b8749179503c6417814b01e2) (q (ReplayFast.packedGroup 6 0x1dc35b86e5079208dc11085f9133d252e04580b3016a1eec50483b328520ff403b921f16fa20c2138c213004609840458f26845b084c04582130046098479380a3045a149c2b6882b232a058c0828159027e1d9a116c3fd080601142fc83a8828b05146664213804609841b48213045a09c401c808102aa055c4a9849315164d1413c82a5099e132c2af8faa84e30c8c1528085010205540ab895309264d1426582ff0a0214346968440845b3c9c05180b50166149c3dd856d02b220ac08293f48427008c1308369064615941528213129608b401c903106d6098419182e503e602640aa88ab099e1af435f872d0c92230c8218615180508b62b28155099e1af435b86bf0e5a230c115822d033609c24a5c2130102084c37dc1551411084e15284730012008c130836906463c9c94f893d0df604fc31584cf0c2e084c02792348df7071c82b85d312961bec66e4a9182ae33344a9462b84c20c8c09f81590082494c821801b032e047a18ac55f10061d9c18a436980460c8c315836915212a8641b8c2f04511ebe3d784d2950b032c0668a84953b16240d44149803600445e78148952318ac0118323152245dc2b28a9d27320c8c0bf80dd166619248bb91c313d6022c5be84831e4e24f482b4a9d88e615942428a910c56435a549c6e90c422e12548c02304c21c02543c565090611cc4f6cda71f911a3601f8f8c8c57008c59983230d1a27b40f882e704ba0d1c50b89570c561bd43648a73294a40bc8d7806900ca06a426793a3045129ce12e81f106464c5441b46f592ae0d1c0f883230bf62094045862f0122095c0d8806716fa1dcc1e486538ca60c22315c95704ba0b9c0f883230c56234c41b86f5044d18ae4ab85fb0c56022c048862e92af0d1c12e82e703e22ccc19187550bb2258c8d891af0c86255c03e86eb045202d405981a90f7606bc04588c182b223044a949638eaa17641a3825d05ce07c43938b33064623e449e91b1235e190c4ab86eb27b608a40218b9f0fe606b44b14a4b81ba285e0bf802293db27b43804883910629fa4f6c68d004615940bf80dd121b09842fd808b03d2066c72288750e4e2ccc1918649121a0ecc3b38ac3027e4ed4352815904f21a0c25589530906474a486c4010806120c2198b7d08621a8c11684cf285204cc2d1468d97561a323d3c5170cb11a3601180090d1a1e9c191825d068e27b4486817f05ce07c47f7806717fe1dcc18449ed83e20184046803d287124365d5834704ba0b9c0f88b3328e204f40ac896b121a144466c47f7a59e133a3d3c68d0e031e9c9cc468d8012008c130868d068e1fdc0bf862b13da02d47f781f11af21c024f6c32302fe0d1c0f88261277a0c247f7897585ce2eac3c5462b868e0b9c0f882610e4e0c8c4ba893d2076004443a82f10bee06b430b862b009e165413f919092eb0d1c0f88261064620dc9de8a790b6e18ac1848595035a09fc88181d7026605623fbc34703e2098400483230eaa17640d780730fee02d405989530f76230452981590c4248848dd47f783e229e403e920f0332294c010407383e206b41a382e704c20024393832311f2258c2fb80730fee46ea4b1c875206202e4184801b0f1523e61a381f1064620dc2db87f78fee18aa346c02304c20c8c34688b500ba05fc7b390c703ae089a45ac02302fe09842b2848508e630f2346c0231b921a3401185650dba098400483231c8a07a443a819b116a02cc10787bb02b20dac4608953023e06cc037930b099e14441ee48c182ba292a45ac26112e91a3601182610e4e0c8c47c85f712c6079445a868d20ca08aa45ac8f912c617c436d8023198a1594243852704c22ccc0bf80810eb222d42678a7f024223024b1c02302fe03742b28023090e0984793893d11f21b6c662896314be133a4b1c02304c205fc2938b33024222d44608a7e91f3008c6e4802304c2159443a848713da23e40ab81550dae122c564866d12c523e6011836b0aca008c24389ed01020c8c0ab815511f2065c14f8273141123e60118565090e27b4130832302aa21d404080090e4e29cc81882e5003607cc18488f9142e16cc8d94a7394e6161c0cd85b729160bfc9d94a738dae285e26786830b221d624f6c26110ea00241918e4503d23c9c11293db127a083c05c836b0612006c4f68bab14131d9c82b84ce93db04fc3c549eba38617ec9e185bb0d4524361a383230eaa24348d891af2322166a486c34703e251c43aa8017121927a635186de93ab0dc401145b7845a16dc11349c39ee62dba4cfc40103d235fa4bac4851e4d193645586208c8b1934322862119e123760f880d9205e003c113822d035a4c4a32cc5150cb20c22460c0cb0f9522d6239888301923e62441c7b115bd1ebe248865928220f2234ac47917dd0f76351865728210ae66bf85d3279e49e215ac1450b460ad20a5c7670db6174c15c84ce81e30f941ec8f0e81df10240678d5c8047008c500814b118215940c28023180203bc078814b091615942b084830ce204e445a84cd11064c2a0a5c0230296117a1bec3dd1e3a443c2fe85d106f9117e65c84e31945052e0118a010296105422f80ef01e20a040ff8565030a0d4c5458625161a067c08b8c0b010e00fc2428473221e4034118849f18f5052e22f802301e215942938c01030a270c0a5449d819e2aa222fc56501e2) (ReplayFast.packedGroup 6 0x8a430b88c3009e22aa15ac8070c8d08960d981b504c20c8c1a280910336066400e82b505821ea418483c904f2008420880a1044a18543158bf50c9108860b081b5004601142b28487198a283c152822106d22eac2fe4369808a17dc2738a3684430da4317416182c2082603086fa82c308243b380451a52159424185470046098419184030ba607640e3806b0a4e24f426781590ad605844ae8687020a20ac38e919502ca42cc16e8d9913cd08260228d290aca120c50787670046098421b85910e0a08240cd822104551c161d2932907a110de3b380450046052c3178a0f06d31fb41e84103948a0842022c023008a2e1c21b8369150e040c50b80dd010e020c4a9813302ae33347f94103886e008c1b48045150e1c143248b7d1afe4e6409f81028e0b218c43e4437804611cc2b28485008a05fc06e89ec86d30114543836900462a4c0bf80dd086d112616f8400886f0c8c130837305f2108c1a5808b02fe04b43828c93014602cc21b84690f7636c40ac819b032e11242f490ef28512a4e011832304c20114543817f01ba0dcc17b82f908462a4c55044498a4e1122550c0dd0aca12146494a9382aa055c040934512a52a1e011804502fe0374543427184e2133a544c0cd01962a02529c5a30bfd292e2cc8f1e904b0d2c59d480783ea4ea23d4c3451155131e2638158809b05440aa804d0f751e8e32480d726a5086e0f8904f04fe133428b8308808b15940118369008a086c321817f04ba07c419187a300ce40bc41b85b7129e042e08582768f4715940118369008a086c12b86438eaa1764173825d03e20c8c321872d235e253c8d887dd106e08a434081ad084606bc05989390bd21eec0ac46438eaa097419186430372383c13d82790f5201f2321c32304ba0d1c3aa86430bb207c43d18621092251c43c2813d10e9190e0f884230c851e8e12e87550bb22a4c173834703e20c8c41b8229016a02cc3dd864328e21e140d4801710ea145c63a464383e220940d782a914a6254a10dc023008a0b9c0bf825d0646086c32181b911b9190e10d8045004606e43aa832304ba1e8c0f88347115601f40d681bb06d2159440386430e5a46bc30f822900861fca403c04500460c8c12e81f1043606b417383690e3a201a43ac55f0e16134a10dc023008a086c3d7887506d2159437c872c84370114011875510ea09743d182e7068e07c41b483230aca1cb410d91b104fe19fc03e48758046011412e87a305ce05fc0f883230e3a2cbc43a87af11a63fbc2db8a459e4209fa43ac0230e3a011412e87a306462cbc2af82e703e20d1c32c85650eaa23e4385840b0d86150490881330f151ebe12e81f106462a823d1c04f277a0c5630b93da8207133c2ee923d151101163d78875008a0da40118565062a05fc06e837109061e8c1f7815702aa020c043895309262a2c26581030abe1f7439647a3890605fc06e837113aa1cb452287110f46364c9cc4a458a7e18a41f683f3247a50a493984cf088e04cc3d449d59afe4e64426c13f1ba51b0e3738d5a862b008c6e48045004621d43d783690aca120c0bf85270d860c54a5c8bf5022604640a889530766213218ac17f08d20c542718b30917f122c45f47af94961eba45bc5ab2351168e1d885cf099d040e17f81030b451b0e23986c2916b157c13548758046372443a46058b16181243ac8750f5d1b0e36188b714a91ebe011847302fe275461e46c395f6247452244f583a23c0a18acaf9116e295a022c0231b920112138c4910d8503ee396862909ea12143d74045808a022c45a405f80be018c985404581f6008c1b5826106d215940228315029b25ac396862909ea053413886bf0f0e141a18ac0fb008a008c1b4856509160dac1308323133e3c9c9de8485072252dc1279411062a2a4628383b10be610024cfc0b501661eec3b3884da616133c2af85dd23dd011607d802306d21594426836b17ea1cb4241853d04c22fd41918f27027e011481886490366056408980b90b46026445581b511861854283494b8d7e48d40fa8506808b122c02280410959213607d802306d21594426836b0906252c38e86490df21d9c20185f30a0e47bc0fa92730c29252e2458315862a1cb2426c02304c2159424382211e4d16460068199038e174c31740fb909a252c07d8213827e021410940fb92962134011836b04c20da42b280fb12d61cb4324862909ea2df40a682710d6e1afc1e485f90b2125ae2af826b0d7a25ac4b6c14d04e125ae27a85d92481252e4a5808b01f51126563882b232a360448284490f622f224a5c84d0046098407d894b02b204144b6871d0c922df44b58e450be617924b5c96b141125b6011817f06d2149c2b68829105645748ca852702ca25b416e8f871589252e09e8133107206644a940fb81f621d62b2848485830bfc0fa82c10d6e0f22426c0fb0aca120a41cc62f0be6071a138c27105811ebe396853f0c52192c21f913d0a26143415284d30d6e1afc1e492eb0b23066c317427184f206cc4a94123832e048a116c55f06d60984191862f1c8a066c401810b036e21343d74221927a00240e385910ba60dac130832310ea18bc72290310172083c00d88fa8427020454840fb80460dac130836906461594109822d04e2252c0d9894b011602cc05a87bb02b2254c41c815d01f6383ca0882c10e5a)))) (q (q (ReplayFast.packedGroup 6 0x1c0238bc5d308011a9e38c86a68e27190431f85e48e230d44493470f8f6a0b4459f436d86560db2360c111022e0082353c3550d4e14049a787130c7e1b020c5c2d515fd06260c4818b0f991c160cf802084470ca41114701a20a0b3c91342ad855a2b6237dc73d0e2d1bd62988e488de31a2c47146c99a6a31b2352d10d07b63c6a34ac1f1069a229233fcd61128d196620285d107f907be07b81ee8c8b0b447a046438e3e4d5a317c6a91acd18ae34a89c684871494121462783ee00822fbd15f1b4116de6d389cc85731a1415c890a8b2337f45bb41418282259a1b6c36d0451121e2ec864688eb0b746b840d7a976035a081c46b020506860cb86e7064e39dc0f9835104e6056ca0881a1033e1cf40a08d9f1eed0c560fb8314886f37f44d84423987219a4625440b9ba22a62189c313264e35da1eec8f71a910dae1b58a1e86ef28649b38b9886d74dbc5ce43698b66116a1a4c30f061a26ba1a2c4790e8d0c561a6901a85f3332c01042c188f2273215dc63b08de0ef215cc5d9279d02be05580af13810ad629e88848567151c15941c3950a070a0a5c2b902950ace2918996852f11cc141426b88e634a2130c29712e108b61a28daa844f16ac8db41d783ae0aea104c6d50411089619a882c818f006406342218db224aa10dd3df19810196032925a84270dc43884211866a4fe2104c1cd05650766199833713a506de239812882c311ac64b4103867e1272056c333291d01ce056918e808b25645c0404388223b9a011c317184500660118323003209741a383730046006412e81f10aca0b9c0398043008a190c03e88730e5901f62af825704d5011609f81bb02fe0d1c0dc86a5175618844ab902f106d010e00c802300e606ec12e82e702fe0d1c0f883230aca01140ec88ab00fa1cb44618837045252940d68043160d01f612e82e702fe0c8c0dc88dd12c50116022802300320974039852705ce0c8c2af871d04d6383c2a38d2904f615ac03e882b014646546c0822080e7006402280230aca0584039810305ce05fc1a3825d03e20c8c396894f0c861b943ee88371fde0bc4a5281b7027a46c4288821a82070b9c0bf872702061b246eb848b0412057c288877304171eec03484ca841305fc0818fef0d920b9c1a3825d03e20c8c0db862707ba0824a52822714e6084437a8974841346c4483827f20b213220dbc34704ba07c419188371b22229ca52410385ce0d1c12e81f106461d544ab91af2362176424280090c4201f462d8229016606a449c87bb035e2302039c16100460064173856500e61cb408186f90f5d040e12e83230eaa46bc8d8869100fa4f6c104407385ce05fc1a3825d03e20c8c39380730f5e3fbc4698fbd0b6e040c11340738e4e0d1c12e81f111f2255c49e807328e105860118b33003205fc1a3825d03e215940b086430d9206dc0af85171f7a1dcc3dd94a500d221d20dbc02302fe3fbc00c82e706461e2c59741618046006412e832302c20764597416180460064173871d008a05fc2a38d290a4e15ac4159169036e05842af820b01863fbc3e5865727f5082e011801905ce1c7412e88f90cfe1e2a0b0c0451a52149c0118019068e09740f883230aca15040b0833b1552030c3aa88f90816082c18a804e841719643614209868e07c419188371b2219fc47d41d9809e0c547de41c393a6033c4ca41b7930a4d1c4c941998ba213220b0ca7b06ee27d2085c0cf139d03ee42889ce8033008c0bf80fb008a0c8c2b28019033206dc08581611afe45dc09f930b099e143428785110bba1adc91a8621041608e20dbc199003203ec01183230aca35fc38093990e5a04fc372930b099e14444a5419981f6275200cc045004605fc07d8019033206da00cc045004605fc07d8019036f1c0423a401981f6008c2b2817f1ebe00620ccc55f10c61c3a0b0c0fb2731053601f83a880330c8c2af887d04d61af42ec93cf03860ad43238019001a2a7207dc0231b92008c191826101f645dc022814d02c205fc04586f105f20d2c085812d08461d9c0cc88f31516524ca148952833304b40228dd729720e440a8840105be133a0b0c14d00460c8c13080fb22ee011459989eb06e60d243c3810a829b008c13080fb008a1594141821c8217263c4e68a3b0fa2286207dc0231b9205840858213008a058407d810b14d2008c13083450aca25ac0cc814d08e906661a285fb0d6218bc0cc896c821703ec045816101f6008c2b2810b0c922df4486872d041207640cb85e5036e20e20ecd37503b108261c88a9083b31d9c0e391ef2465042e1b5876704c20c8c2af912b100608b40db85f903b20ad408540fb82c2008c2b28209042609841a281b5044a0b0435882bf029a03ea160c96d03324bac0f4422584c20d144b54209841208942e992ea844b08940b0802304c201142b2862f1c8a066c0cc82c106d20a0c24289f1139a28ec51b89e10c760b1c87d436984c20c8c2ec8af50c8a267c89b42c18ece19245be86a32466254c00d87bb14110896011836b0ece058413080451666157c8958803045a06dc2fe88b7133e2892110c90513c9058650b80dd0442022c110802304c20c8c0b08565036a075c15a88b5044a1cb437c8323045208ac0f982e4844b2eac0b04221804609841918161068a15940da8221044a07a42fc85fb056a22d4396813f0582) (q (ReplayFast.packedGroup 6 0x122c08e437994764dbc5dc422d86961b9c190853f0e3a14249a1822d0e860e02081c5fb03d103ee06381f5050a03ec56589030cd628ac45487de81f70a1407d852302060de2235c415022a46548b48dfd278e26fa1bcc37901f60a140fa801909c211ac4c78a6b10be2b72270c98f14d611e4315936c88d7006438e8415017a159423584830e1a3d5a24ec4e309c2337207dc7bd050a03ec29380191432152c7c28791232a0dda07dc28506f21ef407d884f00320cfc2a580cf02e61e449e89195093a4dc45db484f86f21ef414280fb003219ac33b884e9153152c7c2879109c646549b88bb4909f213c27188a8909f28dc6a28e0d176903ee14281f50abe2cd459986e70032159406e80fb0916046c4798679109e478414b84850b1e103440885fd1b8239b475a80c90daa042a07dc93701f6288c4a3d36f174103ee9e884e311de03ea49bcd4309c63472427c48b0abe19e447f884f04ed1ef61bc828503ea251c335801916662b744a58547126e4dbc4ca83410f79252e31d8ade928f252c3818019128d252e00c894b13162564531494b95be157c59a894b129e149c14b8950929f23cc2cb494b8032264c9b78a6e928f24dc49cd36f131d24de4c087b114e124ae854837121fd245e291810290470064502852f1361127646c8a4086f70254010437983ea0a141bc849d06f6208a454c8d91a3d208e24e866b27222b72315c54915bd1276553866b10a223e43c84379850a18ac2a5833f093a32b4697895b0a4e0c444b283791a611f7e33b8d0c893b0a1431587df06f60a1419f8cbb197214942718ca309ce322c551816109391f7e315828506f632e42718677194516462c88c848c5707d456581f5050a15943158737154e0ccc56d8add0a4e0c4c56f8863152e0b2c7a0462b83ea19dc2cbcadb09c62b021a2c29721ad0a165e38263868a07d449582630b2e3044411862b018e1f7c6ec82848fbf51645e845979822208c2a485250b2e239a315ca7f16a2245c4e642c188e64db215cc2c10c55098e495834503ea1c841318b43115229fc4e682b9018e2f4429285451d02457441484730ad5098e495834503ea1c841a58b451666208c3ef8545126e098c49c8bd10d56077436f4939a7a23a0249bca5b1306165c9b6492b915207d453f84c117bd243608b815892174b5ca4748a9868a208e3358c0e890f208c2b5890d25e111ee26a8bf6868b242c0fa88a91502273c2438bf9068a2d4c063854b0a4a238426d856b17d211a423c880517e10d164e7854b068a4db45f8846908f620145f44487890e249e26a80c6915322a4485892716a21bb429784e7125624b626e890292572fbc4798be6924f138c5fb446f88de15aa48cc7d505650de61bc84e322ba44fc0b981ef0f1a21b44cc41ef80ae07bc0b24917819611cc432490d8a9645744378ad69217303c33b8a4891ef04fc35f85df099d165e239898283eb07d42cb817f17bd121e47b89ce83eb121c2cb817f184104ee373815b1ef607d409d47a38796421c7bb448782fe165c5008487111213743d141a1864e06823d1c7a30cd632e23d1c4871112151423985270ad623e44154487803205fc500895916fd01160228a0281af158c1ab86e702b603046ca87a301ad08b624386110459242664484dd09b63232483c0770d9514660ba8d3c83fb14640fe48f99bb232ea427c6470bae1322225c44b12f906860d0924c8f47474420687a28ecb14fc314876483e707cc9074597909e165c4e6484f8b2e213c47c80c711fb137460648fba6d650ca47cd36f16a123de9b78b52914f4dc45a94597914e213c62585970a4e23dc45489ae91ef0c442a3833306b624dc584879713b6041426e84e311fa2224a5c89dc914f165c453884f146e138c33b8a2291c72e8448b8d1e914f213c2cb88a690ff122c09c8daf10fe461a453c8a7066625ea453ca3d114e26fc454c4dd018d229e199835b12322c2450e84dd09ce138c0828889142652e4513484f914e238c42788a7115219ac5e348a9818e19ac2a283110f62313c38c80c1025a18dc4548c32909f213c45388e38cd62782427c8a70b2e2f1c1ad884f111213543348bf6909f149c158884f16a22f548a548dd92f22d2245ed36f16a9229e4538bc7117a23046078bd1066225ea460c32702b60d3c139893f0cde504430c48bd939a303c5a8852522960cdc1988c11117a2f4245bc4d5144522d64028a148f8b0ccc23987c4914f165c199897b1471165e1888596914b149c2b6488b8ada27da442c53b125921f619a870090eb49042c391b88557049c1559082850f04c4143483984da3a0409382aa905b110c5c5839b14990046008800d029d201e0608f770db61cda352c32d061103c640380f10d49201e1e983df07c23c42401cf1b079a3c52024c04907491a0e93f93350d0514262848511121225523e8c6c523de176c6d747cb84f2044c98c47b78a5a30b23d7c24903f101d63d7861d0c46198415480748f6b19642834765865219ac3b247af9d3e141c339864100e91e2e3a186f91b291e1e31f86410a0d062e1ad818a8ee718fc28347558a7e378c0fc873c8e1f1c64333870f0cb60aa40fc83c88e1f163c320888a83171c3c0c58c448e871874311873c86db1edc3a181eb06d90ad601085e9056917de2fb885086f70c4419a837a8e8f294c30147018622) (ReplayFast.packedGroup 6 0x240c33c829d06e24ce431f8824853b0d5432083728533151c4d4936d15dd08762b280291f6e1b9c13981b9036e1b04715821d0cc60aa40c287450532144439c421d8aca00a413981b91f6e1b9c0db86c11c564934262821d0cca0aa414e837112aa1d4a14ec3550dce0a6e00e8924843b4b8c40f81b90dce06dc360924d1bea087457091a108022cb4137c56504dd04460888aee85331c74389838084e3092411f874112aa481a137c485052e13d4495421d84e60c847158a43047e16543d482490a2221520dbc15f0629067652c8b0b292e26b208bc565030a00a6014811702d7197c3864117805205ac0bf8565283e034c0ce8329022e18ac045808504de138444484dd09b606da0cec17f0052159412b8db482ef2bc49b789aa82d700a40ce816b04e205dc10e82990e263dda14cd4bb0362179210ecd490cea198c15488c8836f1354667419d805205fc1388565029a05ac8e7864f055236d20bbc0d301aa1b04605416b826e06e46a48c0b01a61b020a6c7371b29045e139858482234dc44d440298b1200a413981ad02fe044408b8671245e5324185888909aa149c2d3856d105645a43798d1c822f15943988157026e06ec49f85650c9e4a046cd826f12be0e9c2428344822300a41398137037205fc0ad814d245e19c4444852702b2041408881170d82259c0fb850f122a0c2c0b584d50ada288a0b5c52723890536014813702fe09c40ac811b0c71034614d87e6805305fc2c4821d0a4e00a40aa816b011602141378177010222c4444856508fe19bc338814d01a246b426a856882ef22242b2847f0e621b144b281b702c211cc53a83131a7d00a60b5821d0b1205fc2b282990e6a19bc32f867111121504014819d053a17ec2c185f1079205dc23f8151094105de2b28c0b02b221a40bb92e904d6120c3078db2805319c4337835302b600a436e81b103d202443ab42998b1208740bf85650e620dd4138c139121a09ba0b5c21d04e205ac0bf88890ce2159432f829902aa1a3428c861d08fe48248d689110b06134c4b2461d911224442c183f9094309ac4b2429982fe162410e80bd0a320a620b5c6cd0b1205fc1a98565095e04e4586826f01aa045c605895f007e00f423f861d094205844ce847302d636a453a44a1a21e08c480685a9094237ec1ec8a5f2251187636b942a89a711cc3ae42998c620a62138c21d04e209bc2c4817f0aca1cc41ba42718b1205fc2b28731043a0d4c08b827106eb187444442718ac204e4586895f0f7e122c570827085331594135848304d244b41ba8114843b08742c4817f0aca197c33884d30e6a222426d84d50ad2022c2fd829d033b067414c429d83d200a4488429986a6056c04882991f3a0a744b544d38b120874338852702fe1594269888909aa169c2b68829105621bc8b4909518e6374469245a7944e28a46ba89fc8ad333445059449171114662b2817f0b121cca269c35302722c34137811712be05643df9173007e140c2898447890a1102137ca8b0c49087610e858902fe111c44485470ad24ffc08d852704de146427084d30ad611a4313829689c34ffc40b802101024e3a269c4e10146134a137c5890a4e046c2a3817f11120034042839d195e028c269856b08d209bc14b44d38a4e134a2b4c589043a111c0bf863889ff067449044d39056465442787bc888f0d4c2b08139161a2a2c43f862529262b8408b8085033a257c2d384d30a06144c248867b0b6616e42d6844710ba07a210ec58902fe087423484ff27fe046c47186271112137426d8569121233946ba8ce28c4f0e44a5b8fc10a163ce49b98155010e259a27fc58902fe2b8431c83530ac204e45868a8b0c4a045c138421d82fe162410e88e302364ffc444826909ba136c31385271212338c27f8ce48c4f0d4c1c894b70a161c5c4b3877f026a189a38bc7df010e1e1438b48e3a7fe0474312427192be169c138421d82fe087431c47df801a071210ec17f0b121594398835302722c3454580d301aa189436082690aca257c10e45898652162413981bb0fbd162633585888e7f238c651473586a6158409c8b0d1516259c08b8085181518e644485651a2229dc26e84d5066e149c849914b174510de21b89fa89eb13d4867458982fe159439a86391112258c2c4861d8d8a1594135848322624a5c258911c8b130ca433185890e7e18744a1496b861207dc40b815892cb417425a913092c705fc2b2873504d218e444492970d8a24da31cc56102722a2c4b381171b9605fc13485650e6a18e4135903c8c73159439a83290e7e187433185e50bbe04e431c495d96e64dbc4f9494b820a252a320c2770c8219944ae49578f0a505c359c5dd099d19061aa870b0d66255a13bc6410d7209da2c4c5870b1217923a0c2490e81257615482768cff19fc6b08c1f1a99146628c877e8e1b19bc38682a90181256e82e84b322391d5e32f82990ead2566281932292af0c1c937491192221b7a4a8c473134d1c36337865f0dae1c323abcf9d0ead189e3139470929f19e4183494b8636149c0b249379ab2437a454c5f30bf20f220bbc15b02ed217e8ca85270f79213e4159195105221bc29393671b022dd46e88bbe8fbf0d4c0ad91910bc91ef66c08faf137d1c361548f768c57095ca1a922484e309c4265453f8642477a284c06d0f4513860fb920e823b))) (q (ReplayFast.packedGroup 6 0x5c43388a26833b0a04014801101f613543388ba082ef19a45d041178cd600a6140801103ea00a40f780fa8053045c0148281002203ec26e852704c60cfc24c854502ee2eec18f817182e242520bbc147146d045e33b802980520a04008811701f5051e4a693e6822f12bc11f936f033900a6140801101f612bc0fa8abd050200440fa8565030a045c140801104c600a407d84af0aca051c0bb822d173644ec54a909282ef12bc2b28d1103da424a0a3c2810022137407d41178502004411f80fa80530a0400880fb095e07d455e823f095e159426e8117212500460a3867102ee004412f8029043e240c0f7c4dd15b500460a3867704de097c0148565154e0044120872c82e32184435915d229205c20c4c7d70fb246540c4417182e206268ae86e102e606240f7425f828e19c412f427184e226f2187c4dd1769097e137821f028e00a42b2825f061e1cb439b8241120606b426e8c811d021e448ca9371146d0c3e014830e84bf09bc10f8147005215945da84dd1206061418a82418482097c3184315843e00a42b2872d061f004426242c1a32a4dc44f8425f84be1b9c08d848b0abe09048f08617009e10e213bcb8313624aec5bc424184ee090412f86790cca0aa41e492190c2a06bc40442418cca253a10fc677028d084e1358458838b0cc454d414f89aa32a20a3c14f0cd6051c5da84e31741051e0a7866b0052165c0a7866b028e11545118147038a053c19486e509c6135424e8d451a5e084c6408273027e06b410e895f2941084e2938335061e152c2434147838a053c109866b0636149c6518d1f068e288c1379367035a097c3c1814718dd084e0a7866b0636149c0e284e308be35141a3826f146e06b412f9367101a32020e2c14f0cd6071419a82131a361374686881f048231bca1b8cea8427149c0a7866b0a96138c26a8d2f048234046fe9195105631da0e2c14f0cd6084c10f89fd038a09ba109c54b0582084a10fc21f038a117a109c14f0a4e152c1099195105615ac27184d514563124120913a842719ac13781c5086e280c12084d91455071638e853e829f07140a789ba838b00a40a7898f029e149c9c581c51472288c37090af27a2152c51d933d299a115c229856b105220ac40e919509363b5a0e2c1c51a3a13543fe8d30838b071410983351215084e65184d50ffa32b20e2cb33116e28aa008c53f0021053e1098527029e087c9b781ad0389053e109852726de152c22a8293029e240c26a8ba5053711cc473414f9666207c0a74293923a2ee213ac22506c5084e9b7821284df004433b821f146e087c1374117a6e21e0c8ae8d2f1d023202008c1170052149c13a811b05260044481829b0a960c5451e84e7142652e450e8a751b490c5613a81170022240c01482930536152c293831d10d61f542b5831388d209ac14ec805052d0a6e4c989910a5e139c4c588f3131100461498275022e149c0bb802909b6137451e8991140628442978011143627cc402812708d23192149c275022e149c4df89bd063e13742738903136623cc37989b5123221aa13ac117271509be2718a22833b15940ce8902822f4dbc13781170022149c46b875116e909c6293875116e509be014852711ae29ba10fc21f022e00449b78527038b1d440e2423f89aa13745d141c596da138c5b9401186420714008421f8052165a109c02914d5071613994c8837b1594444819d89ba424a0bbc35b022d053e3a88b68822311cc0658aa881a31e140e285d30805004601485651f6e05dc3728111002206141a3814f06e6087c11f80d0829f1594014801102ee1b947db821d02a2053c0ce878500d606f48f784ce833b1594014801102ee1b947db821d0236053c189800a8023056408881770aca00a47db8185068e06741098373043e004409e86e5038a174c3a982930539084e2b28029030a056401485651f6e05dc088819d06e2004409e87c7042506761a386e504e606e49268e2b0cc60a6c1b8821f0ea504460bb86e50aca00a47db814f04de046c10e82710a4e25445638829105645744379195033a377c088868b09c62c12137c177029e0564014826f0cee0484138852712a22b1c6328829161645745754271949e138c52b426f82b215947db81b90cee493409f8df525c609c40dd91a082ef00a40a7826f02ee046c0a882751206344455e84d509ba5164638417782ee15940a7872d04de00a47db815900220c5433c848b19aa499c2808cfd05390c562b280291f6e0c540ac8117068e053c396837304de091c1a2813d0aca1e1412481c50ba6100424282971b650d16189890282ef053c0148d0f02ed0c566fa88ea82ef149c0bb895111cd0c4e6888abd09ba51644ae42758f0a524c267406b8f0a1acc0e240118022528413a806a853b0a745258f0a853b0a747849084853b072c2cc90a084df15940148fb7029e045c39692e3053a046c10e8bf304dd0a761a68565029e1cb41b98273249a0564048813f12061e043a992971dbe12c4758427188022cb210ec1b9036e1b020a7c355005215947db821d029e061444b871d04e10a6626a84dd1a3509be4a88b3109c60a620a7c117043a15940148fb7053a09ba035c06b029d0a761aa837104e109be10e8117053a15940148fb706aa0dcc9718213842609bc3c29236853b15940148fb712a20a642718b3109ba) (q (ReplayFast.packedGroup 6 0x7e42838fcb04a20e44a5b8401053b123c46a4251815e158c02286730cc20aa40fc88550cd2008c06284dd09b6094214bc1ed069202ba128c90904a231820f6c045015e07b42348353052d07b62b28011008a02bc7bb80c5063a099493f81ed1a920c840df839121ee19cc34891d7081e13ba0f6c5651eee49fc6ca83570dce056c1bc86fd0df20dd2011c02306360114234829d1471008e29380c50a8a0dcc01181ec851350948f041ed83ea02bc2b588330fc2280415a86ab03d90596a5d8657287d008e057837307960c6c0628011065a008c2938545015e0d5c2b186e7008a159407e8d4901a603542f4856b105620cc8ca916910be1f840518165051212141c894b7284a0b7c24788d525ed0a2600889e1015e352406a804501a617a42b1893b03560e741188967212a0a243e58a05297a320a07ec53b02b604d409780fd04ee4644184851303ee205c1ce82df296208e421f80390f1d0dce18d80af008a00442b2837304ff3ddc6ca832d06ae1b9c0ad873710ea49fc1ba83791a922f3c0df827f21ee2ebc11c81b5081a20d21bcc1371e950dd618481fd24f608e21b9c0af1eee01142b2836b8f42053218dc0af06ae158c02285650cd20c6c234829707220d4c1e5888d07fa507c043808b21ee511c311844286a70e446ca835306c635240df90f70df2110a1b1c13502aa4dca1a9c7871eed0c6e02280af0cd2149c062854506360d4c2b588330fc20d8c0fa81ed14010d8e1b1878b0d763a7c28343639a92035406985e9079619a41ab8563297608b4a5b848f0a0e259c46a8fcb1be10d4e05780c506360d260228669026e52ec8e7812f026a14ec2b186e702b609dc28985dd0ca90d161be8d5f07a10c6e02286690a4e15142b588330fc20c740fa831b03db243c0f64321987e121486190d5096e40aa18ec0af1eee1e1c022431b89ba280a15ac01106921a743cb42778a7614742078884815f05fc02280af1112158409c921106360de415a831d08e6149c34385490ad62d84415919526da09da18ec31b008a02bc44482b50ac204e4908868706f20c7453a8161215e3aaa18ec31b008a02bc44482b50ac204e4908868706f2149c5b0882313f50ad602280af111219a415a431b82fe0114057831b002215944448561027248440de8a690fa106f60de831d0916158409c84cb00d2036c2078095176208e20dec48b0ac204e42658353161a1efc03480d303790c7624585610272132c90885db02b61b948e8840d0a0d0ad62b081392422122c265815b0dca14f492a831d14d21f2c3df8069013a0ad218ec56102721f44908431b818a0c5629d815b0ac204e424584cb242213dc375840d24a90ac64e084791739097e293801113822e745b3824f9b0615aa0b8c56b09b611a445a40af849e09ac2a2817f015e149c9b6856b105646540b8825f28662e6212fc01116f2361c5ab417182e22b9c1b540af82fe093c13585450a4e15ac4159195086e0c447248ea7015e287a127c54502fe093c1bc88b326de2dfa127c17f049e28ec4e68a010e0e26ea127c0450a8a093c0bf825f026e1f2c29384af1476280419b8ee3161211a414b81050c4d09be29d800f001a04641ce888502b2144c01c8087088d097e4f8936f16e10946293833122960c3a127c17f0a8a093c12884730a4e4db42b588330fc225845bf4251849e0de40148a00849f149c0088171067a1a5c6cc824188e6278211fc6ff049e4782116c4dd09b628420ecd02b0966430a0dec5e9296d067682d84b32235051e26d8cdc815b19a4641407d8c762732022c04500fa0764022819d00fb01f40fa8045028e08b40de80ad0a4e08fc2b640ad993e030c4db89c906664f14056422d80fa051c008822d037b01f40fa830d008a03142a281bd136e2d3c293821f8666228a0ded36f144501f6022807d037a07660bf8b7a837b011403e819da6de076203ec045028e004403e8c9f043e288c293936f16ba2e8c2b688330fc225844668b6d035a2ba203ec04500fa251c1ad81bc80fb01140a3885314462e84293914b066231ba022c147002206740bf807d09c60904116804517c109060bf8c9f0022087c501936f170101f60ce81470a42004403e81f5045a44148ca87d91056138c2b681ed939e0ccc05690bf137901f60ce8147193e1484008821f00fa07b40f7c895220907b6061847310ca07ba03ec1ed220a46543ec896106ca0b4403e89f283db00440f6421f82fe3124196821e847f0c344158833232a1f841b28b4905a2229a116c2b10d06354210fc35710a61dec35482510f4e461a0f7c01116c507b627189e2828f05fc0a3873f028e288a0ecc17f13f9051e290814703b244148ca882b02fe15b450041d9802205fc4eb936f16ad06760bf84d51111051e0a381f5220a4654415810d0a4215b40ec8b08828f06740f685210022051c0b891950fb220ac2b687a5035a26b20cec19d03db0cdc58c83370a92148458185490a4200444d781ed0ad60cdc2a486e306221484584836309361f5c40e886f089507b619b8c26833b14840088147232a1f64415817112c2222a0b8c01113ce4dbc5b34147a20a279c6e38b66822f11cc6ab40fb92f22582014cdd1229e2582008c0290ce20a0400880fb09aa045c0fa8ac0822f149c0ce8281002203ec26a811705020044131833f005203ec2a281470636) (ReplayFast.packedGroup 6 0x4e2103c12f040e2e6209ccae716c90446127853d040e04e4097801102222cdc1468b9516be28ac6c182b2822309fc09782070a9609441a18527022226ea103c167052e240c149827f050e149c09c824f025e004413b8b3317ea09c414e8aa329722d945ba8105062e081a14ec75116d50a5e14981670a4e093c0978011052e22944159195053a0a0c4678b6485070e448598905020a028c14185b305110a76097824f02ce09fc14988a504ee04e4390854b0a4e20a4415915d1d023e1446788bd16ea1e8434242978526059c1438527025e235c5c7429384fe152c0b382870a4e093c09789bf13660a3e402846911cd09de13f8167025e0a3c293856d105220ac8ae88cf04ed0a3e09789ba84ff008c0978a6a82cf04e4143824f0a76008c0978011051a2d8c0b38b37174d059e13f854b0a4e26ec239828f0ad620a4415915d232a22840b390b2851f24745c8427f8a4e004452e898114ce298418b856d04fe52e2146c12f049e19a41874287849e008c0978287051a0a3c4818293052e2fd42738270852f149c27389bd123a2ef2149c4e714d90a3e2938023025e0a3c535829313750a3e1468287049e14ec09c812f166e139c5d4428d850e04bc1874287849e04e43348527004604bc26d89031666151c2378829105645746ec8a6f04ef26fc5a08bbe825f04bc13b85270a9609ac2b5882b232a37f41bb4283a96e123433e412f825e0a1c1278283051e4dbc51c8aa3125904be13b8287049e0a0c09c828f051a0a5c26e936f0a4e152c515812f129652e2146d36f05190a5e9b78a3a851f4dbc51b428d8a762cdc26e8a2a840f0b1c1368207292d0a1e13b8527049e0a0c2a58287051a239a143d36f050d0a36234880504d50a0e9b78a0f051a09dc2a588cb0a4e376441582830ad50a36146827709ce152c4658a36851b09dc2a588cb050f093c3348a3884ff268c4154277804624e2127c24f03de2e8212fc47926d50946158825e83df07bc12784e3176907be127813903de2ccc26a8ba683df093c0f789bb04722ee20f7c24f004626040088a5d0a4207ba127d36f14464dbc9c4936f027214840118011131e152c4f084d514562ccc51d812f220908e6290891c846b019c068422d95c6102c56641fd89aa328a0fcc5230ad611e44dd41ed851a1bda0dfd15d0fae25820dec343067e2f8a0b2c1310f95052623c824e8273008c262412f8f0646540978f42826b0d0415d412fa2ba21bc59141158cd223e207ec56b11c2303a06bc15f04ed0316343803c815f0b3c5a34045a2ba21bc4918aea807b06e41a682870041008e0bf803d015e0d5c2b186e7008a056c0088023193e04e45fa848b099605240df8deb00d2378432b80db0d86026c29e86a48047008c13580c501ae008c05e803d015e1594241863104ca434479f811501fa030c0558865173103f6a0f8f2681af00f4011804504d602f42b284830cd2099479f84dd173500f606b8045007a008c0578565090609ac07e883b0e6e030468c90d681fb008c13585650906035c06a804501a600f405780c50f4603f40978087102e256c09a8736825f035409740fd8a8a008c29380af0aca05d42b5895b105620cc39b87e110a6136c07e413582ca1e847bb412f81a617a460540d7815e159464f80c50a8a35242848137283e008c01e852700220cb41ab86e7008a056c241826b0ad620ac41987e109b603f406b8399072e100c40b880703ee194c15440fda32a004407e859112c20b045b5403d804602f405785630dce01140ad85650a7a120c334803d025e0e640de80d3026a1dfc0ba8f770f96123c28e8407082652ec13581ed0a4e0d9a0f6c82916560f720dec56306ae327ca0f8d490a12205c20181f71f9602842088506825f0114334812f037a122c3df41bd815e0114011853d007a19a409781351eee035406985e9037a00fca0483a5035a473a0decc0b025d04d62b186e702b608d428e848f091a1dfc1cf82a8825f008c1358565090602f40578011193e507c6a480c5026e08b43b584db185100f60118565015e120c022853d007a035c06980d50bd222fc256829d26e5035e64f83631a9100f602280af00461594241826b0cd214f405e801101ae034c06a85e9117e12b406286730cc2123c154877f01823ddc20b8c0b010a00f41348231115e0c3a06bc045015e008c2b2848304d619a40088c9f283e352406281370a12151410986730cc220ac41982a9232a1f8406b8f7681fb27649b88b5881af473c1a286d10b21008e0bf8045015e00442b28023107606f464f4023804611cc07e812f015e031402280110aca09fc13283cb026a1cdc06b90cd026e12cc81a413584ca15940088045015e09fc19683570dce056c355813503da35245e781bf21ee195c0fe8309051e08e20f6c39102aa112209ac565090a1b5c86b40fd802204bc05780450aca04d41e5832d06ae158c37380fd1a92034c06a85e902ca43745d891e10512123c13790f682cb1e846b2413586d63dda097c1ed008a02bc33480c5002207e40a38391025e35245e781bf21ee04d43a191d70ce6103439e41358cd20d5c373815b01ae1bf40b2412f87220f2c334853b06ae158c373815b026e04d409794bb239e09dc28981550caa3f2c200414789ba051a0fcc0af03da0f2c1ab8563008a0a5c6a480d301aa17a433986610552))))) (q (q (q (ReplayFast.packedGroup 6 0x7c41a3817f01a903f608384dd014e011c011825d03e20d1c35a817f018e21cc06ad13b04c626446c38ab8814f029c06a80fd0cd2041c26a8527022e288a07ec66903f9035608384dd0046029c06a829902e20cdc293854922763b8a06ac10709ba008c13b81710291029e08384d509ba031c33480a6818f001c6a240a7800e347a023c107014e05fc09a80c701aa1514023802302e20534239852701f9053602389cc818f011c06389cc826b011c0a640c78a4e031a06ac04708f5031e2a48047014e07d415c856b105646541038250808f071406387b1008d031e0238135008e06dc05381f5008e008c063882701a904d61a08023029e031c29384dd0c7604d41de89f908d20584402816a82e3001c2b2877881ab031c51c80d5146d05ae5028a030cd2053e01180c709aa27f2023c0a702fe008c0638047014e07d40a7816b0f8a008c06385450a4a1bb414080071bb623840b8416b847e053e0238023018e053c0cd816b014e07d4293830d11b905ae0038a410cd205aa0a7c0a7029e05fc01180070aca1de465f414f838a008c0638007029d011e05381f50502001c2938023018e15140dc804719ee11e46824047818e15142938046838b05fc05341b9800e008c0638545014e07d40dc817f000e362c64e852704be24120dcc17f140d06de31d8ca082d7001c26e8a3e814f001c0538883131e029e0b580a7036e041c11c8bf70372303c292891c837313743348c0c836f0534053c0a702d5066e0038d1f124e07ba0b5c9cd11b204a20a6c007182104a60038a3a81ab1354060c6691445011e00389e7025233da003c0070dce159406a8355008e00449f7832703e2006407d814d0181059e4f88c5d2866319a0a6c047002219ac0638677053103060e2815b240e05ac060411184b60442060c737029a03048e785be81f70c9c0db821d249a06e438240478046011c0638167189a03ec120819b1986306a0cdc0d5008e031c2a28167189a14944f088b9186603ec22a8a8d048215ac41591690486185c74f91951b02028c41987e1000e159414691ed10a6092c39b8c4b045621c4466819b1601059e011816701aa1c3c02380c709ba312a0b3c0fb008e001c0b388890a8a30cc4f0852308f223ea07dc047000e308206ac04703ea0712023c023038a0354140820d008e149c10f885304f228e407d8c82843f149c14080d50046011c18680c70a8a087c13cc8db0046031c26a85270a8a09e4511421f9472087c60742798626239a106c007038a083411fc52711ae28020fec02303fa031a106c007050203540118cbb008f0d5c38c8dd506561a9c6ca86a1008d04be4c980cd15050096065802481ab008c106830d038a09e409780d5047e0cac31486730506149c2b6882b106646543f0890512c22d240518c81181a468c3aa81371459083611f8007197103560e28023000e08fc0a4830d02ce2224293812f041a20ac41991950fc225841418b4906ca0a04167943318d22fc406a8b26850708fc51b414982ce22242a285271406052464c427980460a6406340d584b6035213bcca504d7249c0114207a8662fba06ac1f128960cac1ab815b23da081c45580d511860bc46364251862e271211fc4dd020d071600384c482cf00640114141866a0712097c141000e008c00c88890a8a04bc292829a825f008c0038019025e22220a0c023000e00644448281028228f4293856d105646548828ae71a42341c14184db19c50506003801909ba2222056c34b0376051a003c023000e097417388970046001c12e832317da001c05680230482006448185450a4e15ac41586330046006448180ad09ba314209dc279028102b6003856502761c74056826b0906008c12e90d6827704ec0038023064609745f68527018e08344158167025d08362a284dd18ed059e8ca8fa715ce340a09dc00700460c8c12e8bed0275051e0f8825d064620dc7de864c8277008c063812f0502051c14c8527112a0a0a097c4dd146d001e0bf8006820f031c0114007820e001c38e856501ba09ac2418fc91b4e16dc50c8917131d041e00380ad8e3a04b40b340478ac604ea003c17f004602b408389cd064608345f6820d16861c84097828506460d2c373827714fe001c6d38046841b006447e8902820f008c056801912061514292829b063e14944c78851019f13443c840ad981e2b7451c80a78a4e2312052d49906c1009606789d0800f031c06e8da708e613540038c6f17ee0a5c59840078562001c57b825117a1001e05280ab014e028c24c83170a4e151414084a511de0cfc003879109b646548598105020e02b43708b170e9600943f782970712319c62f8391047e0a246dc820c815b02b414b8b46808f4ccc342889f247e173441a8611008e08bc05184730561011e280850b0eee011c25642b1952a223c60742ab94460bac4f8429d8d521b7a14bc2c5067e20e2149c13107750a362b180c10e221cda143cca309aa32b213fc6190ba61b7a13bc28518fe2fda138c63b17bd098e2a485270789075635486ad03a9094613682c504a1035e06b88848113022427f425186760aaa127c2ff0d9106f619a81bc840f057434a41f982b6337a0f9c285178904e605981f2825f0a041314025804a18f2091c31105c5044619381228047008c0978111002229ac2a5820703f220ac8ca846b2576) (q (ReplayFast.packedGroup 6 0x27c417d82c3041603bc51c8c7f144614d424584a727061e72077c2850e3e4d541768643139a156c29c816b22a6199c23480ee840b01d45158a01066a01f4142864514721c6c431818b055501d61428a01066a01f41028a370c8a0b4415784d9147227c4511871b0b9626ec10580751bca2862105c9bb140217dc4e64205850a01f421682ef13e101f6105821f1476081451b86f113e201f410689a680fb087c51d8205146e1bc44f88311028e155c16a801f084e08443438121258201f2106c1ad0419087e14281831402087c1428147030628042ad8205146e14e438d832911ca454c33b86751b7e273451189f109b20b2c515857b08d203bc2fb89ba81df0a1438d855b025a187c50c88ff01dd087e2608a38840b051c3358a39040a084e2608a00841b23644e6420b940208160c1828483fb07f40a482830e4e07020fec1fd19721c9465d41fd8e561ca46a141f38306325a0dbceff07b60f3c85a41b588fa05aa0bbc22d02ee06045354177836a2dfc5d389bb036e05dc5b841b7862215441168e81024e1e443ca8793232a47a44078d71173214dca2c8bb90e3e371444c8469171a0eb40658465129215320bbc9bb16fe0cd4116842d177206dc5db866b028e07cc57681fd0f224654882817683fb08140d68b5083e719ac0a3870102ed06de4dd8b7f06fe2d442828d16836b060c11640d581aa0a1203fd15b0485007603f801d009f0c14179804f0c2e08a49e941a182ba144428b815f0416008206ac37101d5019e1818091053d001e014814900ce03cc06a80070342370c0d681b6834309dc168824081e7011c1424067830a05241888029036a47b40618067127e3ddc31b8257036e2ecc5a44067805206d48f680c302921aec07981a10e86019c74f85e5035a001a033c149005206d48f680c301e6019c188821304a207f40238333157e08fa033c1b5005205248f680c301e6068435d815b05a2051c03385e5065230640fd80da834300a40da80c7041a0a34109825b1b0a18dc16a886110da087c0d687ad0fc208ec14340f3805206d40a480f3018e083410980d505aa046c10f81ad03420a1c9e4823881e700a40da86bb029219dc06a800701d61c2c2838165026e1d0c02181b3004217a46e5402981e600a407981f304f203ca0dac1b501e609cc13cc047042509ce13c81b501e607ce1658047051d06d60da829b01a906de0fe82d103e506d6023827904260b5410f81b704e64e740c2834f035a06d4143870704720c9c0cb9411249a179408293ed041909e614d827885770fdc01f92768573177c1d342b58daa0a620c4c3d9104247341374147828e06245464147828e308419a831122c627820c5c48b0a721b942ac88f108b60da428e860b11fe141c2c985d7094d051e0c18146800f001c0c542b3800e119a0e7c007039d0ac600385ea8537001c47440eb800e03aa079c00701e50a660038e22852f001c8ee428f800e27ba143c00713950a160038a2e8507001c69c4279800e27fa13bc00719f509be00384ea84d7001c2764263800e13c212fc00709d1097600384f284b7001c5104251800e3452125c0071a4d090e0038ad28483001c618423f800e311211cc007137108b60038bac843f001c4d2421d800e2cfa109c007146108360038a32840f001c60241fd800e301a0fac00719f107be0038d12838b001c63c41c1800e34da0dcc0071a7506de0038a348337001c66d4189800e0604621405d80ba48b20bec4751f0d05c635c916482d714e4392857a82cf1ba437583c882c310b42f785fb0bea07040a7c71f029e058203dc53900f505861aa92fe829f244c9a8414d800e2cf20a4c0071961051e0038c42826b2ad419a8533062235040c4821082531be47f841178e16010c47f41079dfa42a40748f3c81fb039c7c940e1a15642941ec8007215642947f28821093e2a9206ac00713be27fc1688a30818f001c0be40c581963f3a053c2690f5501ee39288c6808f001c0704029800e3622011c3bf00f5006618680118aa224d2003c0c5018e163406280c7066e041c18880fd018a03540118011008e07c400c8029014e0b9c003856519061d94633852902cd03560638311018a0cdc08380d501fb45446e840d58046004402381f1003200a405389f0818f008c0088019020e011c17384dd050e19c465c40c58046041c00384dd033619c46a240a7864e230473b8c55127d00a60118011008e0b9c2624023818e031401480470046029c0bf823d1519031e0628029014e163461040c5805231340628107093200a426e8422818b00a41358c38814f00a40038c4e8053029c0238023020e031c06a80fd00520974191817f110e2b7402383470a4e51640228783190606ec48280a3028d00a605380c701aa03f446d8527020e135401180470aca32ec014845515ba34746418165026e09bc239877f16c204e406240fd820e136c26a8a39144603f450740d5814e031c06a81070a8a238410940d59472361c68140c7820e136c00380c701aa066c67080fd8a4e041c2a2828e81ab029c0038d46818f0c5c29381070a8a029c00380c7025222e468240c7800e342c520825f19ad029e0538325008e0d1c011825d0f8203f408384dd014e011c0118019000e031c29380d50c5220dc0bf80a3120a1e0c437804504590356053810709ba008c023825d018e) (ReplayFast.packedGroup 6 0x6206ac9c30dbd03369f780fa818f140c8bd40c3815602a45c940ad87762352053c64b0b7220c4408840d0749027e065801e80d301a4843407f813e0c2200cc01f00fe006407580a706e202b406340a781d6006405381c50e3a1c6402381490382001c0a3833106ca0c343eb92c305d600440f780c3019a08b419581ed169a04140c680d5014639341448a79045e0e4410381eb0336121464a84711cdd035603f80eb00321c740a480a7038a011c0a38719000e0cc49618011019a08b45a6818d061a0cac061821303d608bc05a80b3030a205c42e8d48819b030c05381c501d6006438c81c10e3a011c0a382eb03de052400383312586004403f81ff04d2099474f81b10a0d030e37c80ea80ff006403f801f01d602b406380070186185c99b40c380fe007c00c80ad018e011c0a48007028e029c0e2833112c21f643eb830d04da390485687cd06da08b41008b4c815b011c07587190506029c0e281491eda051a03fc01f0032225c1418533063e1b8405381c501d61c840e08047028e09b48d2886710d621b43dc9149266206340bf824306764d9c6c087d3045a028c0f5927c8033029c0e281b90032092c00f8dd110f61f8403f80a7038a05240238961028d01fe0dc8019049605fc05381c528b2090a00cc07f040e029c0e281b9067a007c07580ad0032090c2ab80c3029205cc70487910d1646540fe823d1ce608b2061c0a7038a011c75c81bf028d006605381c503720cf40bf81490536011c0a382c312c24b0c3ec8019232a0c5488281ee815b007c03f82070186032ca11824280ff01fc066801e80ff06e405680d502fe01fa06ac0ad0372007c0238149014e07140a3830d058622b2056c2330565029e05680a7030902b600f80a7048602b406a88d90371035600f80ad01d6029c12180f3028e1c7414191a518fe21840f7915d17ea4f9c12540ad81d603cc0a3820701aa06e438e8283234a21aca249149045a2b9c6c08011014602b206ac0d5040e03bc0e080a7048603cc0a38703034606b40e78783029a2b9c1698011026e08b40f887dc826f07fc0c790a320d903be075835b014e090c366872103fa06e42998eef040e03540d1823d0f064d9c11640a7814e081c079814702fe05241868b490fb245a40779175050503be0798147014e081c105801f02fe05241868b490fb2465488281ef026e35246e180190ac6056c6ea800701dd029e0d6820b01e6051c42981c1026e3524069801f02fe031c0a48563029a23343ec919515ce006409d822d2146029a105c17f037203cc0a3831702920cdc9dc801f01e6051c07591051f1607ba077c01f01d60d6c39b8673018614f407586e70df203bc206851d1022509421f80a308d21db2077c6610b3603ba0fcd0a7037712cc812413b827606ec14d413b83e207e419586290d4e09ec09d8e9f041602d449486808377196c3338629065607e40d681bb049e1ebc1e4421f8b1615ca109c33112c20b0c1368fa50fae13e43e64189893e0622108c6231af9083601f922a841719cc3308d96840b17fc32c860283eb183c22241f383e60f841ef83c71e2d07ce40183e5079e445a0ead3831bd1062e1388cbc826b35ac87940ef86a21bea064c4b109664182060d0e721f2106c7a4407d8aaa291a008c18b003e07d40f98147192e0324679801100fa319c0c08205156d01f60fa801f019233cc0088c9700fa07cc0a380ef05922c94198866b1a0614cc1888e810aa2049c3c89133232a45a408293671b022e64051819726223952008cc971a02082c6828011026a030426c8cea826b07d40f9814703020d4455b8223066a154409a8d02802307d418882cb05aa319c5928181156e00440ea420b86220cdc2a793170d1221ec1af87e105960b545a48c67164a07560d68bee8193007c0fa8c97019234040ea8d0500fa07cc0a383110de2155c6338935027e2fbc96081ad0d0e2c9416a835e83ab34040fa81f3028e325c188881f18ce0cc4165818116222ada064c1f50ab20324682871f053a058424081d50a063712064c1f503e6051c07780c918ce19ac68185330622060455b940d0de507ce140801903e607d200cc14703ea007c1068cf30422060455b820b00322fba108cc67058603ba106c1f500fa083468082d110f2007a106c0ef05860324633420b81de0b3c0d68b24840b0c440fa842d1a0a0d0c33592e11a0503260fa842d1a0a03240a3866b0316340ca0a8c96819304fc0fa85590d6248446758181156e10b468291050f064574a6681f303ea060455b82cf164a06b45f780c9003d03be0c580ef192d062e0c181f481df07d41888181156e0cd41ae87d722ba07d40c08ab72862007a060cc9718ce34040608147066207d432280ef052e3414156807c81df0cc43228d0303ea060455b86f1055e34140c58cf28183319c64b8d0105960cc433b8f411a0501f60c08ab680eb0ed498085d71acd007e00f898f03020a1200fc285030601f41428a01061a01d451d8557018228dc16888270422007c3db8a2b02421a1c4988a2281830a141098a390e4a084c51c8a0100fa03044f886690d1e288a060c213147203041428213147214e407789bb040a082c0d689cc841701d43d98a3a840b280403e887d134d03be46386670b1e09fa03aca0100fa0a142ad80751456081451b842d0e3e190c31786a926aa))) (q (ReplayFast.packedGroup 6 0x386c13280f3028509962ac91d081e703cc9514223807e088a11ec5df1c59088e1d285871c5903ce257823c800f001c075c27720e9001e00381eb095e25cc0759017096641c41f883ed1dee088c2c188810442046c16f400792e60994257906d01e60b7c00388970b05099683a86cf04ca41ea13bc6d520d90996075826484e3055c7ec4265a02e097e2599071095e4a5a075c15501d63bda111cfad01d7034c83880eb211d034e06981d481d7034c122907081a70eac038801901a609c40c740d381a6072491e822281a703ac83782650032088c02a83ab00e22d6c70d85b90c9e034c25583f30b9e1b641108681030208c412f888106524e848f7873b01ce3e0a132c01904e201547ec80270046088c03880770756063c02a825f8c9e1b643ad8f7f046241f412f826484e7193c36c8233042612bc24c8583110219ea138c57920f909be06385c684db05447ec42658416172422890791f061c2c80f4263a336082a130c64f04c103ae0758223a0f625a415840eb875601c41c284010db20eac03883850802173c075802b00aa2d6c70d8223039217e4011875b0ebe193c7bf884b0792097c10582390b92126483c82210d0218243088539065205d491a8fc684bf12bc25986c7057e405a111c3ab00e20e1491e840081d70eac0388385080200ac02a82230fca1fbc7bf87632132008c9e6907b0392173c7b286db01d5088e1d58071070a100411186cd0db20ac483d4223875601c41c284010446072412f426181e61a0212fc5ad0bfe48f483d84b121321fd44258239093203cc9ba4223875601c41c283fd00560154011875b1efe426483d848320fa1054111822d0b4a12643f1907684bb17247c79078809306dc09d9075009241ba09acd63096604d2066c34d0199096e8288dc482530e44372812901ae103404187b484a726346558ab082bb057c0ae88d484a300fc98f424f8a062b2488985c6849b00fc1d1824b8a6a0b6a097c559025e4c2a121d0b9037e4312120c1cf216908fe89281bf222908f62598dad213641c203cc3bf00f108ee1df85e284730efc1374233877e098a117c3bf071908b61df838884470efc1c5421b877e097a109c3bf04b9082e1df83ae840f0efc2f6413b87b604ea102c3d90275080623b813a83fb11c409d41f389ca04ea0f7c3d5027507b61f0813a83d7137c09d41e389ae04ea0eac3cf0275073e1e6813a838b0f1c09d41c1878604ea0dfc3c1027506de1f2813a83570f8c09d40d987be04ea064c0c901b101d606a807480cf0bd403341a38b5e0aea0b8c55f02e105e60b38654809316bc024412f8a6a1564498848b0bb612b43ac800d014d0096012812e81ab006452882fb05da190c317871f02f2157c35481a3035606dc2e6923f0c8e454c30780d4836f006438f829c83570064317871f0abe1aa42818ac9099201b442c81610dbd068e00c8a5105f6190c317871f0abe1aa429a885b09164cd40ea419787a604ea0c9c46509f611820bcc0190d521c7c0bc86df02c205440c2c2a5099d05e652882fb05da0bdc321862f0e3e197c2af8b330d5206140bc8537113215ec99a813b03261b7c2f8829f079207940d19383036e12f40ac41938e3e1aa431786df02c21734337860082f31aa4599871f0c86294417b82ed02f2061613386df03c60a7a0bcca5105da0bdc14f867114a20bb417b862f0e3e1aa47e68e2b0dbe05842e6860103ca04ec0db92e902b105d667f91528287002c4449343120504ce245882f242204cc06b411f81d6007a087c4b3096240ca083c5cf0e45036e81484b52195036682684b5223d034e200818f08fa2832023c6b71ee64da42078c148053007c048804b27be0a941f385bd0bbe064c08781bf1e4e00a41d493df0bbe01bc02381590bd2027425180b183820062023c175008d026e29a8018808f49644048810805302442de804b27be177c0c982a507ce043c0df8f2700de00a40d5804720a2070404d851d2342103420788090792008406d817902ea09f412682608137024402593df054a0f9c2de85df0326043c0df80290356011c82881c11e4e144c04d8ccb2535026e01481ab00964f7c2ef8193054a0f9c08781bf1e4e01bc010809b02f205d406991a10ece12ec96e409b80964f7c2ef8193054a0f9c08781bf1e4e01bc010809b005206ac058826104a60372058cf2702b212f494d40298122012c9ef82a5072216f42ef819307ce02c408781bf020e3c9c0cb80290036026c04e811f01b22564328862081b30f9c79385df00de071406c84c302b1036621c851d05e214dc1918c0b030900a62ef819307ce3c9c0378021038a036406d814304ae06b45be86a3005107161f3929b1e4d06fe02593df0bbe01bc2de8091037e0254010903b2496071421d869b23410716249849500d224020dfc0b100964f7c08785df03260a941f380fd0436071436a83bf039201bc0df41c59f363c1407390ce8383177c0378d52837f17b441f884b25da098a07ed0a901fa3bf20cdc76b03363bb4794410b9512042c4c841b9840a03c60788405027506c620e8cb2834702443f69247084a47420bfc3ad027500a60c0817f0051066e07380e51dc9063e20181f3027506360608f4508323d1a0b9c67f0275056e1c3813b829204ec645414d81563baa0a4c183003104ee0778aaf026f05b400f40ef8302) (q (ReplayFast.packedGroup 6 0x1748174173880205ca138c5ab2285084e1098018849f251400c42418c06008c2fe42278da60ac210ec5b313d1083604e80950d25076e37587f8831b124c2e341839b4e007a0c0ccab002105d60c6801e8217083471f40e981d206dc09d9110818707b40e281971e19019e3018023236d009e09f8067001200642ac8579004e24c498586bf22261d6400692eb014f03c4053804980923ad40db8d68809307b406c8d6c804f04fc0c28067003215e435f92eb004e444c3ac80f1001a192a013c067003205d435f92eb0d6e1bf437c8579030606045d5813f0b8e063c2898157023e09cc6aa86810b76009c49e88d30072034c04681ad021607cc04f8ac0804f063c0138e4d03b608aa013c049004e030c00f417580ce00640c18bab0c6a207c3974049817a07cc5cd80278092009c0e28f52823f00fc3254067823e04fc2ac827100ce2eac09f8159245205d4152817282eb05d40f48227099d07a62d685d10bf905d62ac82a50b5a133c26586b70442140c0ba4067975604fc12782a5099e45f435b806703d216b4113817483d3019c09f8559054a132c28984cf0d7e1adc8be824f1756087410881750b72475ca6981e8843b04fc2ac824f090215ea033c13f054a45f45d58635027e0a9426786b7043a23dc2ac857b175612040338211238d019e09f85590996145c28984cf0d6e055c033917d23e205ec2d9942529a60902139cd9324424932138c2a5261509b682a84b52249098e88582052242180c01190f5236e1b4c11f40bb888a25642219369081a02ec2e342618662117212fc54f066e4544996410f8c06008c7bc40db821e036a0fec5370fe106361008010804706342d785f903fa07740ef802284bb42dc0df90c283fb16bc2fc81fd03be090e15280ea848343340df90c081d703ac0ea813b221507f62fc91fc836306c478781d5220d06c609d81bf1e2906362fc807983fa007a028c05100f101fe03f851c818303040d8818c846f08dc88781ed1e2508de0cb813b1e3908b681680d920550876281813f0a020a942654213831e15e402ac05503aa084a10dccc70a350856327823684273c640db912083d3090c1028240833b40d425990cc82f720446044153a2460532095c7ff0299040e0ce84b50962412a07ac12d002103ce7a881cf1ea903ae78981bf1e3103a678f82051e25034e0698fc5038a3eea069c0d9039e3ee205fc0bf1f6208147dd40bf837e073c7d940559e3e073c78c405381962952024c1cf040a3d32013cf4f040a3d52011cf03027642da003c0131dee009c3668007036e07b40ea813b20ea08c4838906f0ba24602003c00720da004c77b805520e2177c0299017004e1b34369817b20f5001e013897300263bdc07580bf009241d42e78027000e1b340098ef716b6386c1f483ed20de00ac011875f0b5a193c42583c90472126411082610d02220429c83290b0647bc92a8613246902fe0e48049247a41d2024c277004f004c77b804903d2009c150878501d5009e0098ef720da012483a81d1036e009c80b8053017e008c3af884b04be08ca05fc0131dee012483a81b7004e405c029800304be01be3b08232809341b40098ef7004e405c029804920f636b415882a720e202fc11983e907da204c40d906f046249ac3b1802b196e04ac9e68fd901ea03a4073806f1e6e3e0c020837a817f004c77b804920f60ac41529070809301240e4923c8093004c77b80eb004e405c02491ff00263bdc02983e907da41bc01580230ebe16b436c884b04e60872024c0131dee03cc7ec80d3017e0122069c0131dee040c2fc80d307da03aa069c0131dee009c80b805301a641c41f4906f0056008c3af884b042609cc24c826081e7004c0139444817f004c77b8b5b1c3607b40ea813b046241c48378065885e109492a8dec804f004c77b80eb00263bdc0139075017e41bc09d83ed0462019479b80e9003d01960098ef7017e41bc09d802720ea0fb4118801f01ce019205fc02720ea004c77b80bf00263bdc013907507d203ae0699070817f07549749070804f004c77b86ef01d6210401380be81d7004c77b8207036d009e0098ef7004e09b205fc81923f6004c77b81b70466008c257929700aa41c2009c0f3017e0fac8388013045a405a009c0f3017e0fac83883f720ea17140098153046238043fa884b04ee08ca05fc0f3017e08541f880ea842b41c4079815307f6086c2e4907903be085483e421b81e6054c838906f002608c40aa90171c021fd4425821a845b054c1188451089e3e0c83c8257153d086e138849f047102fe837801301e602fc79b821b20e208b412e82790fe909760a982311c02405c228806580ca3e0a116c0f302a641bc10d83fb20e208c40ef825d08a23e0a10dc0f307e241d40ab8fd9056a41b205fd06f01e6004c01881530462106c05f849f04e102fe05f821a8347084c05fd1cd0459004e009906c800f1b34003401382a612bc049823101e64a9483883f107d601a483a906f20f21b5415a85c1017e3f6479b8013202e22346d6415381e60fe41f783f520ea41c4837906d056a3f640d180f307f241d483686d507ea41bc1f790710b8a0ad47ec8153202e08cc02d826284f3212c11941a38966054c80b40f3847a41c407981c5090a08c2079c23d20e2073c83a81bf20de24cc0d1853b038a08c421288ed16b6) (ReplayFast.packedGroup 6 0x5540ab808b0102025c14380a901f21b340ef80fd814206fc8048299224103e618180a1037e40248908263053102a604582a4810b02a45bf4081811602140aa808105ea192a040c08b001202046d1808502aa055c3ac812f04e5025e00e809701160554155897702f6132a06bc1cf21c1028688581cf2221025e04b808b0901025e00f81570116021498f830d0022022c20a803b0392007410080a103ce079411890b702b6035c0ff822b0ed20b9404b82ff0f3e08a4425832b095e09ac366863481af022c20a82010142079c05e8dba8143022c100841500760284152809b014f06fc88b40a1a21a0a9404dc1cf040a441a03bc5ad00ee01fc04d85cf23dd026e918801d00fe0aac2648491099e04f40aa812124e603bc03b92672902026c2f988a9060e185431b8f91003e03f40508f012186039c7cb40a181423c0c11390d481430284553869f19790286112831104ea1f5c8ae886f1f0e11343848ade8137174c120407f80920aac15f807f0992124433d407f857e088203bc2ab004e04fc42688f705e609bc26785030a26145428b807702ae0ff42d781790e8e1cbc37e81b30d8207ec91a407791ee04fc2d687710bfd012624582ab0092055c0a8811924220bd42ed80770012050405340778092054417a82ab2422046c0ab8077076617a403f8a0d01e101fe0af85db01360b7c372828b0a0d012603b82c50916007417885b900920e6403f92d105820bd42e7813f0f76045c8f7407f89160bc4024817107d6131c24582f10b7201240b883b102ce0ecc1f5839901de0aac164813f0f76057c408841110120264283801f058a1cbc1558f27038e0924080404989160bc403b82ab00120504128824b02e20124007800d0432204203bc48b055601dca5c82f1001205041ce813302e2176c71680a680ef0b1424582ab02ae054408d8113242201dc1c8812905be03c203bc151054a0bd202fc27902be467a00ec2ab003a09e4144816d029216cc37c872f0dce017c84e863523b619ec545832709220c240a8813d053e067c4a98021272a2c8403f405f82920aac00e8279051205b437c872f0dce16cc24581330d7243bc54588f3023a035c0a0805f014d0076008801f003a185c026c14d0ff620048ae878d02f900be008846d003d007600f801d061e03bc0a48617005e2ab455d8153286500be00e80ef0292185c15f8aa70256004200ec0ef02922a9c0cc830f02da03bc30b801d1322265415f8993100a2c74560810d04c2261440f8986803b066413c80a102da0aac10885ab059a01dc13883b107664914932802f099a013428e87c9003901360a880ef081e03e440487bb009a3c9c65781a4805f05b410880a1033216ac1668077248a0ecc1388279061e03bc30b82ab048a0564017851d081e103407c88090d8223fc0cd8a8f05a22b8a017c02f1ef901de13c82ab09920ff403b8429087a0e540b381a10a390b36155815510ae132a108c19905560284187816d01de05242578adf02e21b9c1d8821102ae05544d0808b07d60c2435e82cd0c4209a40704211855603c421e8395087206860d08d4a83330aac050816d001205040b8817b009210e4078417b8556444c4d0417185e605540c7414185560904033819881430c3c0b680ef0292185c15585130a2a145c245849115820504050802702e20afc314821082e32b7473280a302f60bba0a0c48b02da0aac189412b81561bd473287890256264a050c0c70922122c0b680a10762188484e40a189261244063830f02da03bc0a4831507fa063c21e8395028204f409f84bf0f760284314862112a61cbc0b880dc8143122c56080c70a26028415f8211932a2ab4538822514f90286397862d21a61834a538b210141050618a80ef09162b04063849102da05240ac8305020a1884108872f109a05049f68992828314b49f68aab0282452c53743158916031c0aa87e3099d0c4e669879b04f60a22187c14901de2a9c18780ef05562b7413d86f905110c3e19b870302da052430b82ab0dda1cbc144851f11bd05b607782ab02d60c3c56e830f003e0aac0b5814902da32ea187c01f0c2e0c4c18787db278d0c3e18980d50292185c65e8335061d0c4e06a80ef15be05240778aa70c2e0cdc187c53311bd0c3624582f086130aac65a43058b4652fa181c24100ce1d2217fc0bd012e455212ec25d038a065c85a420d883e004200cc20d003106360c68018817702ec00c41fd83fa006217bd1c700310bd68be801884df09bc00c425b84b60062179c5c70031092e1258018849b093400c42f1a03a0062132c265003104be097801885df304c00c42eb9fba0062173c9410031031e063801880eb01d400c42e3923e00620dac1b5003105860b0801882d705ac00c414f829e006203dc07b00310b6e44c801885a723c400c42cf8b260062165cdc500310b264988018858f4bfc00c42c5972e0062161c42d00310b0642d8018857f220400c42bba28e0062159d05100310ac68938018855f425c00c42ad8d260062155c55900310a9e2ad8018853b1c6c00c429b8aba006214bc47d00310a3e3928018851b1c7c00c42898af60062143c57900310a162bb8018850715d400c427f8ae2006213ec56f003109ee29c801884f314dc00c4277803215e407441f58032176429b869103ea0f2212fc68904bd09ce2c3927680bb)))) (q (q (ReplayFast.packedGroup 6 0x140a4802d111224bc06d815d020603cc150811312fe004a089c20903760b5a079c0ad01160524016888902aa03ca081c0ad011601ac2348033021e00140a48155005a044c44440ad80d600cc01681c501b237b4862405381de05240168889003e2c4c1888a5500a6181a035c06b0066055c056810307de05240aa802d111207e40aa815700d600cc056810307de05240168889125e046415a8113a18a12cc81640ad80d605241fa83eb02aa00b40ec888880d700cc0a4802d111201ac90480ad218a12cc0aa902c815b00b490481cf050e4332035c149005a222401990cf039e430c84d815521aa12d411640338292045c01984af0772055406d806b1abe0672019c4af07720fe4019815503b100ce0aa83f702260fe404584af0772055c06d80330bea16ac8e7821f071e0a9c017897700be02b2019c11903b2036c2e781070bfe1b34017849f082a09e415d82e70a1a11040c880070066068a08cd0b50966409a08bc02d1111044e0ab8fe70292065c1f88157005a22240aa892e821f03c41fd810d805a4a5a081d0b7219e42a415a8fea81e7505c3c285dd01b500de0798119055600da080c31119d2521456f40f987f247fa033c067021e0b3a07bc58b298903ce155830d073a00de01b813281c302ac55d40d7850e03a486c80ea800700b40e482770dba000c97480ea808709ec14e804322a502f621c83a8804b009405e81c2819f0c4476a40c3831e055406480d90205030607981c501b23d4a05ed193109102de32782d8815309fc21d40498292012203cc31f0a56033c5a0404385da0b1a01dc149047a01e40aa802d1112040c2ee88890206047c327803b04f20b2c44481030d9602a4077803f073620b40b283c9293e010c0308952808702dc8b98043035a1922054c03b04f2222408182cb007e4c9421e85b50c9e1b2c1e480a902ca18349078061004102a607780dd035a467201dc03f007619b41d240a7a0ba07bc83140a18b9a1d3a04dc2ab0511020636c936880cb0194040408f85064952040c5db0eb2003498f406f80de07b40ea911c80df3c640e28f1c80d7161c36c824080c715540bf8b152105015e13d91528063015c018400b80ba055400582bb00c6173c90081e704b9018e0a4806303ce4812031c27905120aac011c0db1111002e02e800100ba002c01181e70c06055436d80790205008e02e800b0046180c0aa86db01b5008e0118d5f02aa036a02ec0c30361016e0a4888880b3055409a405780ae06fc87240578756070406b403785561eec25f805e806300c4878403592362ed2018c20521c100b60aa808100020014016818d11aa0bcc24885170a2a133c17a89571f521a3494681f7057a0e4c21a402d82aa02040138956800b00fc03183eb0119000e8ff85ad0fed000604080050002009c3c24001800a018c040815502ae03bc25783f1010e0fbc00e8001000600d47fb8ffb083200b47b18031013603840ff8ff90b42106410b8fdb298e1fa4423926322d63ff2018cf2f01ca007a016c05d05620042001c001000a0fbc00e83f101de000c7d1805d056203040084003800200141f890e507de00740ab8ff502aa40dc07b90e31cce05740438081055612bc02b8003005a1b3c87690eb050a12ec92a80310542051444888d50efa023c02f8099095203047a280e5112500c68718fc708a643a2016c06f05421e12001cff5095e00b40198f4520fe026c10b80e0800312bc0ab8155000a0fc41f7801d0002000c040815d0062411407b83b100c601ac150814511aa023c01b8fb31122015c3be81d72116061c01984a8806f0fc415c90b880630ec425786d5046620547b58f710062075c84640318b3e12bc36a823310322104409926b0476170403184af00d60a840188891208e45ac813403180623e547c790bc80630ae42b38fb48007400480186d50b3e08cc40c8841047617047f385672009000600283ef003a057404383f10762018c0ab830d010205542578035006e1b54119881510321a64420805900b6000492f81d70461000625786d5046620644208815108a0004001803101423f4c03782a100d502862d08419047616042e0861b03fe026c799916b1e59026e05b80bd01320baa02dc1d71fc501660e68206806f12bc0aa808107e2021c1f7801d006a05740ab81491bce402c80784190b4a01647f094c7006e1fac3f7884b0e9a08cc36686d31fda404c80882850c9e495402d86350d020afc37e8605056e099a02dc2811516065446a820301323cc202cc081010e057403185bb07621fca01ac49f031200d411c88150d321dd4117859d0b52169482f805b213d0016040815502ae0524257809b010e02841fd8287014e02a402c849f031200d411c88150d321dd4117859d0b520014826909100b703e49424005806a127c11c88150d3208bc2d4859d0afa204c7bf87750312082c002805b2506408407cc2810351016680984af0daa08cc4098f7f20121714105805900b63f447ae824704cd02a604d80a107f60a1c88880a7013602841fd8287095e1b5411988131efe442c0aa84af0b8a082c02d9048814f026c05083fb050e055c25791011ffe062487640a182aa133c040923c81370554267808123fe00541438097812e036404d4097812e07140cb9108812f029c8864015814206fc1029120801f003c00a808c8103) (q (ReplayFast.packedGroup 6 0x5ca014c02320c608140e781b7209241541118ef48047005c82e8481206a005c82e83ed0292077491e801ba0aa41ac26784b11111005e01780170036071482a401b8036005c011904908d2009652f90d9001a0b1471f401b802e0364831401784f2008c8248469002e0b9c153829b0052006c0128ef507fe41542288f8122ce28ac258906b089e41a4015949f0fe100ae2ea874e804b005c014846900e24a5c0c7401b88d200ac83480251dea006c0c74025804641241ff9055004a4f5c81a402b88a63e0481a824701b900a6011904907d2415401482e7054e192412490348047065c015802f002e008c1c2846905ce014c15d82a7060202847c0845320d100ae0178023070a11a41f882e70576415415380a10053113c834402588a23e02011c469014e00bc1c282e701620fea00dc0e700d23e0200ccef5036e0a0c1f39049252e12bc00c8f35005206247eb4019a52e386470b801b20d649542578ef507ce41240158297003202740118f8101c601443af884b004a08ca014c029252e3bd40db8297003641ac0208e171c3202e404c808e80533bd42f0905d035603c405882e71419009636a904080370fbc1f690631dea006c011c1d12081006e1f690630d9e0f9c82485c30b424fcc41f884b252e12bc1194019a6b60834833401785560b9a009c6e507421094007cf730b72147440887ce800f000c2c581c901ee063c0dc839504f202c494b878527be011a002c31f1975000e0028003000e0a5c00783fb00a6057445d400f800e0a5c00180050392012c3bb8df5001e04e400b818f0106057442181c91bea1ddc193801901221d4c0094019829207241338012802f001c14b80030b7a07246fa80170ba6022a00bc0070722000c0e48df50eee012c2de8279052e03bc0488149000a10ac746820f002e004c0c7801905f6006c1ac82a705b601fc144851d1112041c24b80ff01b5006e673801a8033001c14b80050392000c2de8e8d002e004c0c7804b0032006e32485d300d5006615382db288d005e00181c91bea083c2de8e8d001e1ddc13c8007052e02440a48005019a0064a388061293209640c782a9002d006600181c90b7a3a340038297000a0064009818e80330d5417d8003012207243bb8df5019a012c2de8279000e0a5c0a4800507ee2f9400bc0171112241c06d40178136041c267400f800e000c0e48df50eee0a5c07780911fde037407d823504f2001c14b80ef00060724041949f1012111444e8012800f000c00281c9001e311c003821306de180a003c00700a5003e0018005001e005c9108052802f003c0018005039216f40258777248e19dc00c801b04b6180c00b401b83921ddc923814901bd006692381c90eee37d433b827901de02440a48289058a0a9c33888890c06034c06186870d8a0334012801e801f000c00281c9001e1ddc9239221024a084a00bd2210425003e00180052442001e14380ea8007072400785d325b6000c007857f01de072403085e70ba6055c0a48297010e001c00b82690c42254c4bb8292802f004c00140078032459a001c00f0292001413c80030052005c04d8889003625bc01181c90f0200c400381f903963c042598ef28047003c01480050006005c00d896f029209e404d8889039200c449b4017800a003c00180170037014c2d781c924cd005e00781c9000a000c02985af020e00a41ca824f05b617bc4b7803100360c1c00b80a103ea095c12a80391e721f1c7d4802280733984059803d014a0342011c1491112000c0e4800f005225bc018800500a616bc12783950bde041c00d801703ea013c12a8257060e059c06d94990262125c054401b829207240a593cf0045005e0e4803116fa086c00280530b5e059c083830725be007413f80bd092e006c00b803d0f8d00c60a4826704d209245be4029801e001400180530b5e072417e4003801e052401480311112072414b80030c0500c60078297005212bc06b402983920a5c3e1400f800a003c014818f086605ca014c155029200b4444800f007200140e480ef293e0184046829707f6024c1c9843d005204d42ee928d060e0f2496f916b002500a60308149005a222400281c9039a004c064826922d61774480400f800a00a4009800f000a0a5c1fd83930052052401688890392099c13482470116024c2ee8031039a0162018c149005a22240aa80c8801f007c0e480050052003c01680ef22ce00c404b80c101a6024c01f80e503c20a52018c287039200a400780ef22ce055c03092ad006202fc01982d501f900ce0a480cb154d00a60c78297042500162ef82a500520e4c002829704f20f242068033088900a62ef82a5000a0724014829701e200b480340298ba20fa415682b1081a25bc9324005815a00a40028149021a0724134805c815b0a941f485d1052e09e42d683c9227a00ce00e9296800b0a9414b8279000a00cc2e88621227a16b41e44033821a001401982a4800b072400282a507d209e414b80b501660e4c2159297055652fc1d9816705f1022e13c83c90c424792014c1c9054a00a414b82790ba20fa42d883c9081a44f40c882ee80530a9414b802907d6043a014c2a5052e00a4078406b87922df40d3405d80ba001c0e581cd1e09017600388771df9014e1fe805c80670a5c078401382aa055c056808b00d611a40198053021e) (ReplayFast.packedGroup 6 0x14c01c40098002001407781f31581001e3ec91950075001609b8149000e00bc00880310036185c31b80050012328c0068cbb0cee0a740a38cbd0686012a004c00f0a6210242aa803d002e00cc170849f09361082003c04d0012052402782970082014402d8037005a007465180070a5a00f45898015220a002c5bf814701462a2c1588089004a008201ec7830f1a4574436803d212a32f414e8cba8017027c00a8d81120a058c5bf8cbb028e041415f8111197a062c8ad4005801600fc18580570009002e1978343001632f2020c001013e013c7e78cbd053a32ec01484d9194500260008149001200e60f5805a8013013400480390902010401b8ca2808307cc0004039809a000402481f319450096026942907660854012818e8037027c2aa804100720b7440587990035014e024804d8d9a00060778000806b005c891804c801b4f8c01a4003850e0a5c13c800300ce0032028c6e70dca1cba00cc39500321eea00fc0e1003d006600c805e809f0064173404d829a007a025c109003d011e039801e808b048c00f40419136007a01fc319003d00f65a0801e807750cc00f403988c6007a01ad2bb003d00ce148801e80373e1c00f40179ae2007a00ad367003d004e00c84cc801f02ac00f400b80321c52001c0190511000600b8033003e04dc0058181003e000409b8a6b0016523c3ec91951ce6000c56e400b866e0cc40054003803e000409b8a6b002619a456f8d2b1581000600f8003066a0604001800f050e0004090833500f9003e007801f04f20b2c01d400f803e0cd40c0400386b6000c56f80d511120b0c146800f00020b6c0aa82e900ea05fc1098fc30b5a053c0c1400f803e0b0c54b83310301000e00c801f06b61b8c19b85530006505456e866b02d60b8c195805700f619a40a3801104a6120430f80ab003600f44444003803e0cdc143828f15ba0edc53f8003028e31fc5608f6d152e06b432e8cab001e2952001c1f115ba0d6c00a8a9711ea3744444816d0cbe2a2c01a80111336000c01081af14a900ce00b83110071005e0a48cb9002e007c008853101562a9c0178033007e32f41a18319021200143358146807f007c204855501aa0b0c4448c5d2106018c3ca816101d9005e00f8aa7197209e40198555007e32f414680d505960b0c16d888908d2005c62e403f803e2a9c5a08791232a45a484a8cbb0cd60b8c3348147010a05a4651403d8bde0872018c04d003d004e00c80d505a605ac147827b0cd206d40008031002605540754037809200dc1438000802f05fc00b403b866a3e1c8ae87d7020100e600f918315b500d619c801e801b0034018c001048a01b442c82ce801b003410940218042254c04a81fc800300641738000805709e405d4029852e2012012c14900ed008e13d8b3880330524012831100460064155888905360a9c56d825f15bd009614d8019154d008e14d8019154e0a9c56f8023282a2b72011c29b003219ac0a38023220a19a4560402380320a6c55382a7232a009200dc48903a605a200cc01b054e00640de82ab11120a6c0c18ec322ba1f5c8ad81010315006e00c801b05360a9c0de85430386373a00dc2a71979006615582a70032222400f80cf1979006600f82ab11120d0c14d801900663e1c7e787911972006c08a8ca280370aac444829b00663f3c65c8079003632ea00cc02304fe0062012c7d90201008e01182ab111251641a180cb1f0e3f3c8ae87d71a2e150c6a18c831a3a19c435781ad015e051a011c2ab111251641a180c51f0e246c3c89195004a350c6418bb7220a008a012d1691b09008e00a814680330aac444801900460f5c99740238556222400d8acf01ea00d200dc66b028e4414022878280330aac44483110032051c33b866b04be346a00cc2ab11120d0c4138181055604b401a891b02ed005e74081270f2a1e4c0b791e9101e13f40c984b90c6e1a1c167401583b60332007c0030021003614381550001001e14b800680172a5c1618ade800b0c440024001801a003c000823d0029000600688570016003c006800100b6005c0ef80f8802f003c11f84b104d9002e007800d0016025c0008157018e0bc402d909b0dbe078c0f58d1a8017003442b800f001a000402d895b02ea09e400588d10511003e0068017001e055c01d80c7005a093402d82790512482415384b3003202dc1364019a23a0364890400f801a00b42409209084a23b4141814304fa005c00484b31d62003a006c00d00de08dc0128019225207b478f4019836e036478e400d801a006402a801b01d20024032401b9af606dc7654019801a005c00c84b5030a016a00ccf23036e44d2006c00d075603ac00b84b300b60bd4085400d801a00640a4801b1111006618186d9099d003600c800d14c900661218e3f0b5e0acc151843100320bd40a1801b84da47fc0ee90cc80330a8c71f842525e6002496990d904ca373400f40179c32385c00b905d00320a5c01190630036415453281e910ae43640068ef5055602048e8813b1c7e412200dc01720ba006414b801b03aa3bd200dc3ab0046418c00b905d0292006c41e90348047005c82e8019052e08140e781b72092415477a802d07fd00660158fd700323bd40119063002e417401483f520920ad4820402b8032055c77a401980e205640119063002e41740388019141a))) (q (ReplayFast.packedGroup 3 0x4e01d8010800f05240028aad1576001c080400f800a2b7c0008149000a005434586891112009c54b400d800a0524553804d02920014006888900922b0400b83370032004c0078010802701340a48005002e0cdc006888900922b0400e8009002a1a1c00c80a312b207f42218013072a1eea00cc3110a5a0e0a00bc149009a0014004800d11122ab40808049003a1f64560919522d238ec84a80a3003e2b94015895908861b9400c400d80020054344800c802b00140a48aa7002a001456f92750201005619b800d800a2b7a005c04d029200040028adf154e012415f8ac115ba098463f8a97103e051a004c0010012) (q (ReplayFast.packedGroup 2 0x4401d80350f12185c3b7802305ee010c02b8a6b028e0abc02380450baa29fc3b98ac08013000c004909510d645240094009800a2b72001c149000200140038003052e0afc381800b15ba222401484d91581000e026800700060022003c149000a2a9c006800f052e001c19b8bdd001a003c14b87d9232a) (ReplayFast.packedGroup 0 0x778149000a2a9c0008005000e002414e80030622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40174 : (runProg 6 (evenMask 217) (s40174,get4 s40174 0) p40174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s40174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,Z7251,(R u1 Z3 1)⟩,⟨Z1102,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1102,Z1102⟩,⟨(R Z1868 u108 108),Z5574,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2677 u120 120),Z6254,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z3988 u72 72),(R Z7513 u92 92),(R u76 Z175 76)⟩,⟨Z1307,Z5232,Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5702 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u122 Z2996 122),(R (R Z6530 u64 64) u92 92),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4423,(R (R Z7722 u64 64) u92 92),(R u65 Z452 65)⟩,⟨(R u93 Z1494 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z6820 u24 24),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4769 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5461,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6034,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3430,(R Z7067 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3738,Z7314,(R (R u65 Z34 65) u81 81)⟩,⟨Z1138,(R Z4884 u72 72),Z1138,Z1138⟩,⟨Z1946,(R (R Z5604 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2770,(R Z6360 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z244,(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z7556 u64 64),Z244⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨(R u122 Z2170 122),Z5733,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3026,Z6572,Z3026,Z3026⟩⟩,⟨⟨Z512,Z4525,(R Z7786 u64 64),Z512⟩,⟨(R u93 Z1527 93),Z5383,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z5850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3297,Z6876,Z3297,Z3297⟩⟩,⟨⟨Z927,(R Z4792 u72 72),Z927,Z927⟩,⟨Z1759,(R (R Z5490 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R (R Z7117 u24 24) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R Z7352 u64 64) u92 92),(R u65 Z66 65)⟩,⟨Z1177,(R Z4903 u72 72),Z1177,Z1177⟩,⟨Z1972,Z5642,Z1972,Z1972⟩,⟨Z2831,(R (R Z6451 u24 24) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4227,(R (R Z7651 u24 24) u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1409 u92 92),(R (R Z5294 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2232,Z5754,Z2232,Z2232⟩,⟨Z3046,(R Z6628 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z550,Z4580,Z550,Z550⟩,⟨(R u29 Z1568 29),Z5410,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2381 u78 78),Z5868,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3322,(R Z6976 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z4812 u72 72),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u44 Z1820 44),Z5514,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2576 49),Z6138,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z7143,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3873,Z7386,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1238,Z5212,Z1238,Z1238⟩,⟨(R u39 Z2000 39),Z5669,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u122 Z2978 122),(R (R Z6490 u24 24) u64 64),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R Z352 u103 103),Z4292,(R Z7688 u92 92),(R Z352 u103 103)⟩,⟨(R u29 Z1472 29),Z5310,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2253 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6712 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4684,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z5990,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3357,(R Z7041 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z1027,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1027,Z1027⟩,⟨(R u44 Z1836 44),Z5539,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z6200,Z2628,Z2628⟩,⟨Z3619,Z7209,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R Z7264 u64 64),(R u1 Z11 1)⟩,⟨Z1122,(R Z4859 u72 72),Z1122,Z1122⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5579,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z6270,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,(R Z3999 u72 72),Z7523,Z183⟩,⟨Z1321,Z5241,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3005,Z6538,Z3005,Z3005⟩⟩,⟨⟨(R u14 Z466 14),Z4448,Z7735,(R u14 Z466 14)⟩,⟨(R u93 Z1499 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z5815,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R Z6831 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6048,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7334 u24 24),(R u1 Z38 1)⟩,⟨Z1143,(R Z4888 u72 72),Z1143,Z1143⟩,⟨Z1956,Z5614,Z1956,Z1956⟩,⟨Z2780,Z6368,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z261 14),(R Z4044 u72 72),(R (R Z7635 u24 24) u92 92),(R u14 Z261 14)⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨(R u122 Z2181 122),Z5737,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3031,Z6584,Z3031,Z3031⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4539 u56 56) u120 120),(R Z7807 u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1533 93),Z5388,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,(R Z6890 u92 92),Z3306,Z3306⟩⟩,⟨⟨(R Z933 u81 81),(R Z4796 u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1763,Z5496,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6102,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,(R Z7122 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R Z7361 u64 64),(R u65 Z70 65)⟩,⟨(R u83 Z1181 83),Z5197,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1976,Z5646,Z1976,Z1976⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6458 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z308,Z4236,(R Z7656 u24 24),Z308⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨(R Z2236 u108 108),Z5759,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3050,Z6668,Z3050,Z3050⟩⟩,⟨⟨Z556,(R (R Z4607 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1582 93),Z5415,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),(R Z5907 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,(R Z6987 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z989,(R Z4819 u72 72),Z989,Z989⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6156,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3585,(R Z7151 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R Z7394 u64 64),(R u65 Z127 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5217,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2030,Z5677,Z2030,Z2030⟩,⟨(R u122 Z2984 122),(R Z6498 u92 92),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z366,Z4308,(R Z7693 u92 92),Z366⟩,⟨(R u29 Z1477 29),Z5320,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2263 44),Z5797,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6734,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4696 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1640 80),Z5443,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u44 Z2446 44),Z5998,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3382,Z7045,Z3382,Z3382⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4839 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1847,Z5548,Z1847,Z1847⟩,⟨Z2652,Z6214,Z2652,Z2652⟩,⟨Z3635,(R Z7229 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7281,(R u65 Z21 65)⟩,⟨Z1128,(R Z4865 u72 72),Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R (R Z5583 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6280,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u72 72),Z7533,(R u1 Z195 1)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,Z6550,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z488 76),Z4463,(R Z7758 u64 64),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5368,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),Z5842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,Z6842,Z3259,Z3259⟩⟩,⟨⟨Z906,(R Z4781 u72 72),Z906,Z906⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6060 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z7093,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7339 u24 24),(R u1 Z42 1)⟩,⟨Z1147,(R Z4895 u72 72),Z1147,Z1147⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6380,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z270,Z4196,(R (R Z7641 u24 24) u92 92),Z270⟩,⟨(R Z1384 u19 19),Z5278,(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨(R u44 Z2197 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3035,(R Z6598 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z541 76),Z4551,(R Z7817 u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5858 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3313,Z6911,Z3313,Z3313⟩⟩,⟨⟨(R u83 Z969 83),(R Z4802 u72 72),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6122 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,Z7128,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3850,Z7366,(R u1 Z89 1)⟩,⟨Z1190,Z5202,Z1190,Z1190⟩,⟨(R u39 Z1984 39),Z5650,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z6470 u24 24),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z321,Z4244,(R Z7662 u24 24),Z321⟩,⟨Z1426,Z5302,Z1426,Z1426⟩,⟨(R Z2240 u108 108),Z5772,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3061,Z6676,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4656,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z5962,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,Z7001,Z3333,Z3333⟩⟩,⟨⟨Z1009,(R Z4824 u72 72),Z1009,Z1009⟩,⟨Z1828,(R (R Z5528 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3594,(R Z7176 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7503 u24 24),Z141⟩,⟨(R u29 Z1267 29),Z5221,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2037 39),Z5690,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u122 Z2988 122),(R Z6504 u92 92),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4343,(R Z7699 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z5325,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5802,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z6747 u64 64),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4715 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u80 Z1652 80),(R (R Z5450 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2471 80),Z6010,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3397,(R Z7057 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5556,Z1854,Z1854⟩,⟨Z2663,Z6228,Z2663,Z2663⟩,⟨Z3642,(R Z7236 u24 24),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3730,(R Z7309 u92 92),(R u65 Z27 65)⟩,⟨Z1134,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1134,Z1134⟩,⟨Z1936,Z5593,Z1936,Z1936⟩,⟨Z2754,(R Z6292 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R Z4023 u72 72),Z7542,(R u65 Z227 65)⟩,⟨(R u122 Z1351 122),Z5255,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2136,Z5722,Z2136,Z2136⟩,⟨Z3019,Z6564,Z3019,Z3019⟩⟩,⟨⟨(R u76 Z500 76),Z4496,Z7772,(R u76 Z500 76)⟩,⟨(R u29 Z1507 29),Z5375,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z5846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3291,(R Z6855 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z921,(R Z4786 u72 72),Z921,Z921⟩,⟨Z1753,(R (R Z5477 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6070,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R Z7110 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7344 u92 92),(R u65 Z62 65)⟩,⟨(R (R Z1171 u19 19) u24 24),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨Z1967,(R (R Z5634 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u39 Z2801 39),Z6396,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4215,(R Z7646 u24 24),(R (R Z295 u72 72) u78 78)⟩,⟨Z1402,Z5282,Z1402,Z1402⟩,⟨Z2215,(R (R Z5747 u56 56) u120 120),Z2215,Z2215⟩,⟨Z3042,Z6610,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z545 76),Z4564,(R Z7848 u64 64),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),Z5406,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z6950,Z3317,Z3317⟩⟩,⟨⟨(R u83 Z979 83),(R Z4808 u72 72),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R Z1814 u103 103),(R (R Z5505 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6130,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3566,Z7137,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,Z7373,(R u1 Z101 1)⟩,⟨Z1198,Z5207,Z1198,Z1198⟩,⟨(R u39 Z1994 39),Z5656,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2939 113),(R Z6478 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4252,(R Z7676 u24 24),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1438 u12 12),Z5306,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2245 44),Z5778,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3080 122),(R Z6688 u64 64),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4668,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1604,Z5433,Z1604,Z1604⟩,⟨(R u109 Z2409 109),(R Z5982 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,(R Z7026 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u83 Z1019 83),(R Z4828 u72 72),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u44 Z1832 44),Z5533,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6190 u92 92),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3615,(R Z7203 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3885,(R Z7508 u24 24),Z164⟩,⟨(R u93 Z1292 93),Z5228,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z5698 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u122 Z2992 122),(R Z6516 u92 92),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4397,(R Z7707 u92 92),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5337,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2300 45),(R (R Z5807 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u122 Z3195 122),Z6798,(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R u80 Z758 80),Z4724,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2481 80),Z6024,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3418,Z7062,Z3418,Z3418⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4849 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5569,Z1863,Z1863⟩,⟨Z2670,(R Z6246 u24 24),Z2670,Z2670⟩,⟨Z3651,(R Z7242 u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7252,(R u1 Z5 1)⟩,⟨Z1114,(R Z4856 u72 72),Z1114,Z1114⟩,⟨(R Z1869 u108 108),Z5576,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2679 u120 120),Z6256,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z3991 u72 72),(R Z7514 u92 92),(R u76 Z176 76)⟩,⟨Z1309,Z5233,Z1309,Z1309⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5703 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u122 Z2997 122),(R (R Z6532 u64 64) u92 92),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z455,Z4427,(R Z7725 u92 92),Z455⟩,⟨(R u93 Z1495 93),Z5350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z6821 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4770 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),Z6036,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,(R Z7083 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7316,Z35⟩,⟨Z1139,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1139,Z1139⟩,⟨Z1948,Z5606,Z1948,Z1948⟩,⟨Z2777,Z6362,Z2777,Z2777⟩⟩,⟨⟨Z247,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7559,Z247⟩,⟨Z1366,Z5261,Z1366,Z1366⟩,⟨Z2171,(R (R Z5734 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3028,Z6578,Z3028,Z3028⟩⟩,⟨⟨Z524,Z4527,Z7789,Z524⟩,⟨(R u93 Z1528 93),Z5385,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5851,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R Z6883 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z930 u81 81),(R Z4793 u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1760,Z5491,Z1760,Z1760⟩,⟨(R u49 Z2526 49),Z6094,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R Z7118 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z7353,(R u65 Z67 65)⟩,⟨Z1178,Z5193,Z1178,Z1178⟩,⟨Z1973,(R (R Z5643 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6452 u24 24) u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4228,(R Z7652 u24 24),Z300⟩,⟨Z1414,Z5295,Z1414,Z1414⟩,⟨Z2233,Z5755,Z2233,Z2233⟩,⟨Z3047,Z6654,Z3047,Z3047⟩⟩,⟨⟨Z551,Z4584,Z551,Z551⟩,⟨(R u29 Z1569 29),Z5411,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,(R (R Z5869 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3323,(R (R Z6981 u24 24) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4814 u72 72),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1821,Z5515,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6146,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R Z7144 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7387 u64 64),(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5213,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u39 Z2001 39),Z5673,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u122 Z2979 122),(R (R Z6492 u24 24) u64 64),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z354,Z4296,(R Z7689 u92 92),Z354⟩,⟨(R u29 Z1473 29),Z5311,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2254 44),Z5786,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6719 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4688,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5439 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z5992,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3359,(R Z7042 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z1028,(R Z4835 u72 72),Z1028,Z1028⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨(R Z2649 u56 56),Z6204,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3620,Z7210,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,Z7266,(R u1 Z18 1)⟩,⟨Z1124,(R Z4861 u72 72),Z1124,Z1124⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5580,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2713 113),Z6272,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4007 u72 72),Z7525,(R u76 Z187 76)⟩,⟨(R Z1329 u58 58),Z5242,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u109 Z2110 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3006,Z6540,Z3006,Z3006⟩⟩,⟨⟨(R u14 Z476 14),Z4452,(R Z7740 u64 64),(R u14 Z476 14)⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5816,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z6838 u64 64) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4775 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z6054 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7335 u24 24),(R u1 Z39 1)⟩,⟨Z1144,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1144,Z1144⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6370,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4047 u72 72),(R (R Z7637 u24 24) u92 92),(R u14 Z262 14)⟩,⟨(R Z1381 u19 19),Z5266,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u122 Z2182 122),Z5738,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3032,Z6586,Z3032,Z3032⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4540 u56 56) u120 120),Z7810,(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),Z5389,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z5855,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3309,(R Z6900 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R Z934 u81 81),(R Z4797 u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,(R Z7124 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7362,(R u65 Z71 65)⟩,⟨Z1184,Z5198,Z1184,Z1184⟩,⟨(R u39 Z1980 39),(R (R Z5647 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6460 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4239 u56 56) u120 120),(R Z7658 u24 24),(R u39 Z309 39)⟩,⟨Z1420,(R (R Z5299 u56 56) u120 120),Z1420,Z1420⟩,⟨(R Z2237 u108 108),Z5760,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3051,(R Z6670 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z557,(R (R Z4608 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1583 93),Z5416,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z5954,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,(R (R Z6991 u64 64) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z1003,(R Z4821 u72 72),Z1003,Z1003⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6162,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3586,(R Z7162 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3878,(R Z7397 u64 64),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1254,(R (R Z5218 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z2032 39),Z5678,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u122 Z2985 122),(R Z6500 u92 92),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4319,(R Z7695 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5322,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5798 u56 56) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6736 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R u80 Z1642 80),Z5444,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6000,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3392,Z7047,Z3392,Z3392⟩⟩,⟨⟨Z1042,(R Z4840 u72 72),Z1042,Z1042⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨(R Z2653 u56 56),Z6216,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3637,(R Z7230 u24 24),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R Z7282 u64 64),(R u65 Z23 65)⟩,⟨Z1131,(R Z4866 u72 72),Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5586,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z6286,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4013 u72 72),Z7535,(R u1 Z201 1)⟩,⟨(R u122 Z1342 122),Z5252,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,Z6552,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z489 76),Z4467,Z7761,(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R Z6847 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z907,(R Z4782 u72 72),Z907,Z907⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6062,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z7107 u24 24) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7341 u24 24),(R u1 Z43 1)⟩,⟨Z1148,(R Z4896 u72 72),Z1148,Z1148⟩,⟨Z1963,(R (R Z5621 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2785,Z6382,Z2785,Z2785⟩⟩,⟨⟨Z283,Z4200,(R (R (R Z7642 u24 24) u64 64) u92 92),Z283⟩,⟨(R Z1386 u19 19),Z5279,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u44 Z2198 44),Z5744,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3037,(R Z6600 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),Z4553,Z7835,(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z5400,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3314 u120 120),Z6913,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u83 Z970 83),(R Z4803 u72 72),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1800,Z5502,Z1800,Z1800⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6124 u24 24),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3542,Z7131,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3853,Z7368,(R u1 Z90 1)⟩,⟨(R u83 Z1191 83),Z5203,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u39 Z1987 39),Z5652,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6472 u24 24),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z340,Z4247,(R Z7663 u24 24),Z340⟩,⟨Z1428,(R (R Z5303 u56 56) u120 120),Z1428,Z1428⟩,⟨Z2241,Z5773,Z2241,Z2241⟩,⟨(R u44 Z3062 44),Z6682,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4659 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1593 93),Z5428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5964,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3335,Z7003,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1014 u19 19) u24 24),(R Z4825 u72 72),(R (R Z1014 u19 19) u24 24),(R (R Z1014 u19 19) u24 24)⟩,⟨(R u44 Z1829 44),Z5529,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6186 u24 24),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3596,Z7180,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z147,Z3882,(R Z7504 u24 24),Z147⟩,⟨(R u93 Z1281 93),Z5224,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z5691,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u122 Z2989 122),(R Z6510 u92 92),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4352,(R Z7703 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5328,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5803 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z6767 u24 24),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4716 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1654 u92 92),Z5451,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2475,Z6012,Z2475,Z2475⟩,⟨Z3399,Z7058,Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4846 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5558,Z1856,Z1856⟩,⟨Z2664,(R Z6232 u64 64),Z2664,Z2664⟩,⟨Z3644,(R (R Z7237 u24 24) u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3732,Z7310,(R u65 Z28 65)⟩,⟨Z1135,(R Z4873 u72 72),Z1135,Z1135⟩,⟨Z1937,(R (R Z5594 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2757 u56 56),(R Z6354 u24 24),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4027 u72 72),Z7544,(R u65 Z232 65)⟩,⟨(R u122 Z1352 122),Z5256,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u44 Z2140 44),Z5723,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3020,(R Z6566 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4499 u56 56) u120 120),Z7774,(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5376,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3293,Z6857,Z3293,Z3293⟩⟩,⟨⟨Z922,(R Z4787 u72 72),Z922,Z922⟩,⟨Z1755,Z5478,Z1755,Z1755⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6072,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3488,(R Z7112 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7345 u92 92),(R u65 Z63 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,Z5635,Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R Z6398 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z296 u72 72),Z4216,(R Z7647 u24 24),(R Z296 u72 72)⟩,⟨(R u83 Z1403 83),Z5284,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2229,(R (R Z5748 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3043,Z6612,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z546 76),Z4565,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5407,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z6951,Z3318,Z3318⟩⟩,⟨⟨(R u83 Z980 83),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1815,Z5506,Z1815,Z1815⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6132,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3569,Z7139,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,Z7375,(R u1 Z103 1)⟩,⟨Z1228,Z5208,Z1228,Z1228⟩,⟨(R u39 Z1996 39),Z5658,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u122 Z2973 122),(R Z6480 u24 24),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4265,(R Z7680 u24 24),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1439 u12 12),(R (R Z5307 u56 56) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2247 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3083,Z6694,Z3083,Z3083⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4677 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u109 Z2411 109),(R Z5984 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨(R u83 Z1021 83),(R Z4829 u72 72),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u44 Z1833 44),Z5535,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2615 113),(R Z6192 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,(R Z7204 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3886,(R Z7510 u24 24),(R Z165 u12 12)⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z5699,Z2048,Z2048⟩,⟨(R u122 Z2993 122),(R Z6518 u92 92),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4404,(R Z7708 u92 92),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),Z5339,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5808,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u122 Z3196 122),(R Z6805 u64 64),(R u122 Z3196 122),(R u122 Z3196 122)⟩⟩,⟨⟨(R u80 Z759 80),Z4728,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u108 108),(R Z6026 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3422,Z7063,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4850 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),Z5570,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2674,(R Z6248 u24 24),Z2674,Z2674⟩,⟨Z3671,(R Z7243 u92 92),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7253,(R u1 Z9 1)⟩,⟨(R Z1116 u24 24),(R Z4857 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5577 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2680 u120 120),Z6260,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),(R Z3995 u72 72),(R (R Z7521 u64 64) u92 92),(R u76 Z181 76)⟩,⟨Z1310,Z5234,Z1310,Z1310⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5708,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u122 Z2998 122),Z6534,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z459,Z4435,(R (R Z7729 u64 64) u92 92),Z459⟩,⟨(R u93 Z1496 93),Z5356,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3233 u64 64),(R Z6823 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4771 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6038,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7084 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R (R Z7332 u24 24) u92 92),(R u1 Z36 1)⟩,⟨Z1140,(R Z4886 u72 72),Z1140,Z1140⟩,⟨Z1951,Z5607,Z1951,Z1951⟩,⟨Z2778,Z6364,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z249 14),(R Z4039 u72 72),(R (R Z7633 u24 24) u92 92),(R u14 Z249 14)⟩,⟨Z1367,Z5262,Z1367,Z1367⟩,⟨(R u122 Z2179 122),Z5735,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3029,Z6580,Z3029,Z3029⟩⟩,⟨⟨Z525,Z4531,(R Z7796 u64 64),Z525⟩,⟨(R u93 Z1530 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5852,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3302,Z6887,Z3302,Z3302⟩⟩,⟨⟨(R Z931 u81 81),(R Z4794 u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u49 Z2528 49),(R Z6098 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3508,(R Z7119 u92 92),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,Z7356,(R u65 Z68 65)⟩,⟨(R u83 Z1179 83),Z5194,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1974,Z5644,Z1974,Z1974⟩,⟨(R Z2835 u120 120),(R Z6454 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z302,Z4231,(R Z7654 u24 24),Z302⟩,⟨Z1415,Z5296,Z1415,Z1415⟩,⟨Z2234,(R (R Z5757 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3048,Z6656,Z3048,Z3048⟩⟩,⟨⟨Z554,Z4595,Z554,Z554⟩,⟨(R u93 Z1580 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3324,(R Z6982 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4815 u72 72),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6150,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3581,Z7146,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,Z7390,(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5215,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2002 39),Z5675,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u122 Z2982 122),(R Z6494 u92 92),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z357,(R (R Z4299 u56 56) u120 120),(R Z7691 u92 92),Z357⟩,⟨(R u29 Z1474 29),Z5312,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2256 44),Z5787,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6720 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4692,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨Z3373,Z7043,Z3373,Z3373⟩⟩,⟨⟨Z1031,(R Z4836 u72 72),Z1031,Z1031⟩,⟨(R u44 Z1838 44),Z5545,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2650 u56 56),Z6210,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3632,(R (R Z7227 u24 24) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7271 u64 64),(R u65 Z19 65)⟩,⟨Z1125,(R Z4862 u72 72),Z1125,Z1125⟩,⟨(R u109 Z1905 109),(R (R Z5581 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6274,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4009 u72 72),Z7526,(R Z190 u72 72)⟩,⟨(R Z1330 u58 58),(R (R Z5243 u56 56) u120 120),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u109 Z2115 109),Z5714,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3008,Z6546,Z3008,Z3008⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4455 u56 56) u120 120),Z7742,(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),Z5363,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,Z6839,Z3245,Z3245⟩⟩,⟨⟨Z883,(R Z4777 u72 72),Z883,Z883⟩,⟨Z1736,(R (R Z5469 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R Z6056 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7089,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7337 u24 24),(R u1 Z40 1)⟩,⟨Z1145,(R Z4891 u72 72),Z1145,Z1145⟩,⟨Z1960,Z5616,Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z6372,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z263,(R Z4048 u72 72),(R (R Z7638 u24 24) u92 92),Z263⟩,⟨(R Z1382 u19 19),Z5267,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R Z2184 u108 108),(R (R Z5739 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3033,Z6588,Z3033,Z3033⟩⟩,⟨⟨Z538,Z4547,(R Z7811 u64 64),Z538⟩,⟨(R Z1552 u78 78),Z5397,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5856,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3311 u120 120),(R Z6905 u24 24),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u83 Z967 83),(R Z4798 u72 72),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u39 Z1770 39),(R (R Z5499 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6115,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3536,(R Z7126 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7364,Z87⟩,⟨(R u83 Z1186 83),Z5199,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u39 Z1982 39),(R (R Z5648 u56 56) u120 120),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2839 u103 103),(R Z6462 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4240 u56 56) u120 120),(R (R Z7659 u24 24) u64 64),(R u39 Z310 39)⟩,⟨Z1422,Z5300,Z1422,Z1422⟩,⟨(R Z2238 u108 108),Z5768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,(R Z6672 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z558,Z4616,Z558,Z558⟩,⟨(R u93 Z1590 93),Z5417,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5956,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3328,Z6992,Z3328,Z3328⟩⟩,⟨⟨Z1004,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1004,Z1004⟩,⟨(R u44 Z1826 44),Z5526,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2602 113),(R Z6166 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R (R Z7501 u24 24) u92 92),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5219,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2034 39),Z5688,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u122 Z2986 122),(R Z6502 u92 92),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z375 u16 16),Z4332,(R (R Z7696 u64 64) u92 92),(R Z375 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5799,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3158,(R Z6737 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4708,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1646 80),Z5447,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2469,Z6006,Z2469,Z2469⟩,⟨Z3393,Z7054,Z3393,Z3393⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4842 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5554,Z1850,Z1850⟩,⟨(R Z2654 u56 56),Z6218,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3639,(R Z7232 u24 24),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,Z7285,(R u65 Z24 65)⟩,⟨Z1132,(R Z4867 u72 72),Z1132,Z1132⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨Z2731,Z6288,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R Z4015 u72 72),Z7540,(R u65 Z221 65)⟩,⟨(R u122 Z1343 122),Z5253,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u109 Z2128 109),Z5720,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3017,Z6554,Z3017,Z3017⟩⟩,⟨⟨Z495,Z4476,(R Z7768 u64 64),Z495⟩,⟨(R u29 Z1505 29),Z5372,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z5844,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z6848,Z3261,Z3261⟩⟩,⟨⟨Z908,(R Z4783 u72 72),Z908,Z908⟩,⟨Z1751,Z5475,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6066,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R Z7108 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z7342 u24 24) u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1169 u19 19) u24 24),(R Z4897 u72 72),(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨Z1964,Z5622,Z1964,Z1964⟩,⟨(R Z2786 u120 120),Z6386,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z292,Z4203,(R Z7643 u24 24),Z292⟩,⟨(R u83 Z1400 83),Z5280,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u44 Z2199 44),Z5745,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3038,Z6606,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z543 76),Z4556,(R Z7842 u64 64),(R u76 Z543 76)⟩,⟨(R u29 Z1556 29),Z5403,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5861,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3315 u120 120),(R Z6931 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u83 Z971 83),(R Z4804 u72 72),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R Z1812 u103 103),(R (R Z5503 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6126 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3563,Z7133,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7369 u64 64),(R u1 Z92 1)⟩,⟨(R u83 Z1192 83),(R (R Z5204 u56 56) u120 120),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u39 Z1989 39),Z5653,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),(R Z6474 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4248,(R Z7665 u24 24),Z343⟩,⟨Z1431,Z5304,Z1431,Z1431⟩,⟨(R u44 Z2243 44),Z5776,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3072 44),Z6683,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4660 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1594 93),Z5429,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5974,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3337,Z7010,Z3337,Z3337⟩⟩,⟨⟨(R u83 Z1016 83),(R Z4826 u72 72),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1830,Z5531,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6187 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z148,Z3883,(R Z7506 u24 24),Z148⟩,⟨(R u93 Z1286 93),Z5225,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z5693,Z2041,Z2041⟩,⟨(R u122 Z2990 122),(R Z6512 u92 92),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z406,(R (R Z4356 u56 56) u120 120),(R (R Z7704 u64 64) u92 92),Z406⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5804,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),(R Z6778 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4719 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),Z6014,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4847 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z5567,Z1857,Z1857⟩,⟨Z2668,Z6238,Z2668,Z2668⟩,⟨Z3647,(R Z7238 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,Z7311,(R u65 Z30 65)⟩,⟨Z1136,(R Z4874 u72 72),Z1136,Z1136⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨Z2768,(R Z6356 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u72 72),(R Z7545 u64 64),(R u65 Z233 65)⟩,⟨(R u122 Z1353 122),Z5257,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2145,Z5724,Z2145,Z2145⟩,⟨Z3021,(R Z6568 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z505,Z4508,(R Z7775 u64 64),Z505⟩,⟨(R u29 Z1509 29),(R (R Z5378 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R Z6862 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z923,(R Z4789 u72 72),Z923,Z923⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨Z2522,Z6078,Z2522,Z2522⟩,⟨Z3489,(R Z7114 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7347 u92 92),(R u65 Z64 65)⟩,⟨(R (R Z1173 u19 19) u24 24),(R Z4901 u72 72),(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨Z1969,Z5638,Z1969,Z1969⟩,⟨(R Z2809 u56 56),(R Z6400 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4219,(R Z7648 u24 24),(R (R Z297 u72 72) u78 78)⟩,⟨(R u83 Z1404 83),Z5292,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2230,(R (R Z5749 u56 56) u120 120),Z2230,Z2230⟩,⟨Z3044,Z6616,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z547 76),Z4568,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z5866,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R (R Z6971 u24 24) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u83 Z981 83),(R Z4810 u72 72),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R Z1817 u103 103),Z5507,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6134,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,Z7140,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R Z7376 u64 64),(R u65 Z115 65)⟩,⟨Z1229,Z5209,Z1229,Z1229⟩,⟨(R u39 Z1998 39),(R (R Z5659 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u122 Z2975 122),(R Z6486 u24 24),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4276,(R Z7683 u24 24),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2248 44),(R (R Z5783 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u122 Z3089 122),(R Z6700 u64 64),(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4679 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5436,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2412 109),(R Z5986 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨(R u83 Z1022 83),(R Z4831 u72 72),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6196,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3617,Z7206,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3983 u72 72),(R (R Z7511 u24 24) u64 64),(R Z166 u12 12)⟩,⟨(R u93 Z1299 93),Z5230,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2067,Z5700,Z2067,Z2067⟩,⟨(R u122 Z2994 122),(R Z6520 u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4407 u56 56) u120 120),(R Z7710 u92 92),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5342,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u122 Z3197 122),(R (R Z6818 u24 24) u92 92),(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6028 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,Z7064,Z3424,Z3424⟩⟩,⟨⟨(R Z1091 u81 81),(R Z4852 u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1866 u108 108),Z5571,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2675 u120 120),(R Z6250 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3672,(R Z7244 u92 92),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3683,Z7257,(R u1 Z10 1)⟩,⟨(R Z1119 u24 24),(R Z4858 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6264,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z182 76),(R Z3996 u72 72),Z7522,(R u76 Z182 76)⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u120 120),Z5710,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,Z6536,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z465 14),Z4444,Z7733,(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),Z5358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5814,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R (R Z6828 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4772 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7085,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7333 u24 24),(R u1 Z37 1)⟩,⟨Z1142,(R Z4887 u72 72),Z1142,Z1142⟩,⟨Z1953,Z5611,Z1953,Z1953⟩,⟨Z2779,Z6366,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z258 14),(R Z4043 u72 72),(R (R Z7634 u24 24) u92 92),(R u14 Z258 14)⟩,⟨Z1370,(R (R Z5264 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨Z3030,Z6582,Z3030,Z3030⟩⟩,⟨⟨Z531,Z4536,Z7806,Z531⟩,⟨(R u93 Z1531 93),Z5387,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5853 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3303,(R Z6889 u24 24),Z3303,Z3303⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R Z4795 u56 56) u72 72) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1762,(R (R Z5495 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2529 49),(R Z6100 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7120 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,Z7358,(R u65 Z69 65)⟩,⟨(R u83 Z1180 83),Z5196,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6456 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z305,Z4232,(R Z7655 u24 24),Z305⟩,⟨Z1417,Z5297,Z1417,Z1417⟩,⟨Z2235,Z5758,Z2235,Z2235⟩,⟨Z3049,Z6660,Z3049,Z3049⟩⟩,⟨⟨Z555,Z4604,Z555,Z555⟩,⟨(R u93 Z1581 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5871 u56 56) u120 120),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3325,(R Z6984 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4817 u72 72),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u44 Z1823 44),(R (R Z5517 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),Z6154,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3582,Z7148,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3876,(R Z7391 u64 64),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5216,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u39 Z2003 39),(R (R Z5676 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u122 Z2983 122),(R Z6496 u92 92),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z360,(R (R Z4300 u56 56) u120 120),(R Z7692 u92 92),Z360⟩,⟨(R u29 Z1476 29),Z5318,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2259 44),Z5788,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6730 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4695 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5442,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u44 Z2440 44),Z5996,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3375,Z7044,Z3375,Z3375⟩⟩,⟨⟨Z1034,(R Z4837 u72 72),Z1034,Z1034⟩,⟨Z1845,(R (R Z5547 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2651 u56 56),Z6212,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3633,(R Z7228 u24 24),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7278,(R u65 Z20 65)⟩,⟨Z1127,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z5582 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6278,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,(R Z4011 u72 72),Z7531,Z194⟩,⟨(R Z1332 u58 58),Z5246,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3009,Z6548,Z3009,Z3009⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4456 u56 56) u120 120),(R Z7747 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1502 29),Z5364,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5841,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,Z6840,Z3258,Z3258⟩⟩,⟨⟨Z894,(R (R (R Z4780 u56 56) u72 72) u120 120),Z894,Z894⟩,⟨Z1737,Z5471,Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R Z6058 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7091,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R Z7338 u24 24),(R u1 Z41 1)⟩,⟨Z1146,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1146,Z1146⟩,⟨Z1961,Z5618,Z1961,Z1961⟩,⟨(R Z2783 u120 120),Z6378,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4192,(R (R Z7639 u24 24) u92 92),(R u14 Z267 14)⟩,⟨Z1383,(R (R Z5273 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨Z3034,Z6596,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z539 76),Z4548,(R Z7814 u64 64),(R u76 Z539 76)⟩,⟨Z1553,Z5398,Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3312 u120 120),(R Z6906 u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u83 Z968 83),(R Z4800 u72 72),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1789,Z5500,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6116,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3538,(R (R Z7127 u64 64) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7365,Z88⟩,⟨(R u83 Z1187 83),Z5201,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u39 Z1983 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6464 u24 24),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u39 Z320 39),Z4243,(R Z7661 u24 24),(R u39 Z320 39)⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨(R Z2239 u108 108),Z5771,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u44 Z3060 44),Z6674,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z564,Z4652,Z564,Z564⟩,⟨(R u93 Z1591 93),Z5424,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z5958,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3331,Z6993,Z3331,Z3331⟩⟩,⟨⟨Z1005,(R Z4823 u72 72),Z1005,Z1005⟩,⟨(R u44 Z1827 44),Z5527,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2603 113),Z6170,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z7168,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3880,(R Z7502 u24 24),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u29 Z1266 29),Z5220,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2035 39),(R (R Z5689 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u122 Z2987 122),(R Z6503 u92 92),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4336,(R Z7697 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5324,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5801,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R Z3179 u58 58) u64 64),Z6742,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4711 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1648 80),Z5449,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2470 80),Z6008,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3395,(R Z7056 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4844 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1851,(R (R Z5555 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2662,Z6220,Z2662,Z2662⟩,⟨Z3641,(R Z7234 u24 24),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7308 u24 24),(R u65 Z25 65)⟩,⟨Z1133,(R Z4869 u72 72),Z1133,Z1133⟩,⟨Z1931,Z5589,Z1931,Z1931⟩,⟨Z2734,(R Z6290 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R Z4016 u72 72),Z7541,(R u65 Z226 65)⟩,⟨Z1350,(R (R Z5254 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2133,(R (R Z5721 u56 56) u120 120),Z2133,Z2133⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4491,Z7770,(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5373,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),Z5845,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z6850,Z3263,Z3263⟩⟩,⟨⟨Z920,(R Z4785 u72 72),Z920,Z920⟩,⟨Z1752,Z5476,Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7109 u24 24),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R Z7343 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1170 u19 19) u24 24),(R (R (R Z4898 u56 56) u72 72) u120 120),(R (R Z1170 u19 19) u24 24),(R (R Z1170 u19 19) u24 24)⟩,⟨Z1966,Z5624,Z1966,Z1966⟩,⟨Z2787,Z6388,Z2787,Z2787⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4207,(R Z7644 u24 24),(R (R Z294 u72 72) u78 78)⟩,⟨(R u83 Z1401 83),(R (R Z5281 u56 56) u120 120),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨Z3041,Z6608,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z544 76),Z4561,Z7844,(R u76 Z544 76)⟩,⟨(R u29 Z1557 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3316 u120 120),(R Z6947 u24 24),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u83 Z972 83),(R Z4806 u72 72),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R Z1813 u103 103),(R (R Z5504 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6128 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,Z7135,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3856,Z7371,(R u1 Z99 1)⟩,⟨(R u83 Z1193 83),Z5205,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u39 Z1993 39),Z5654,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R Z6476 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4251,(R (R Z7666 u24 24) u64 64),(R Z347 u72 72)⟩,⟨(R Z1437 u12 12),Z5305,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2244 44),Z5777,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u122 Z3079 122),Z6684,(R u122 Z3079 122),(R u122 Z3079 122)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4664,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z5976,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u83 Z1018 83),(R Z4827 u72 72),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6188 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,(R Z7187 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3884,(R Z7507 u24 24),(R Z163 u12 12)⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R (R Z5694 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u122 Z2991 122),(R Z6514 u92 92),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4371,(R Z7706 u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u58 58),(R Z6794 u24 24),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4720 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2477 80),Z6016,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3417,Z7060,Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4848 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R Z5568 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2669,Z6240,Z2669,Z2669⟩,⟨Z3649,(R Z7240 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,Z7312,(R u65 Z32 65)⟩,⟨Z1137,(R Z4875 u72 72),Z1137,Z1137⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨Z2769,(R Z6358 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),(R Z4032 u72 72),Z7552,(R u65 Z239 65)⟩,⟨(R Z1354 u92 92),Z5258,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2151 44),Z5732,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3023,Z6570,Z3023,Z3023⟩⟩,⟨⟨(R Z510 u78 78),Z4519,Z7785,(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5379,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2329,(R (R Z5849 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3296,(R Z6873 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z926,(R Z4790 u72 72),Z926,Z926⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7116 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R Z7351 u92 92),(R u65 Z65 65)⟩,⟨(R u83 Z1175 83),(R Z4902 u72 72),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1971,(R (R Z5639 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2828,(R (R Z6450 u24 24) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z298 u78 78),Z4220,(R Z7650 u24 24),(R Z298 u78 78)⟩,⟨(R u83 Z1406 83),Z5293,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2231,Z5752,Z2231,Z2231⟩,⟨Z3045,Z6624,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4576 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5409,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z5867,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z6974 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z4811 u72 72),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨Z2575,Z6136,Z2575,Z2575⟩,⟨Z3574,Z7141,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7383,(R u65 Z116 65)⟩,⟨Z1232,Z5211,Z1232,Z1232⟩,⟨(R u39 Z1999 39),(R (R Z5668 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u122 Z2976 122),(R Z6488 u24 24),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4289,(R (R Z7687 u24 24) u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2250 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6710 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4680 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5437,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2420 109),(R Z5988 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3355,Z7039,Z3355,Z3355⟩⟩,⟨⟨(R u83 Z1025 83),(R Z4833 u72 72),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u44 Z1835 44),(R (R Z5538 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6198,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3618,Z7207,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3984 u72 72),(R Z7512 u92 92),(R Z167 u12 12)⟩,⟨(R Z1304 u81 81),(R (R Z5231 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5701,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u122 Z2995 122),(R Z6528 u92 92),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R (R Z7711 u64 64) u92 92),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5810,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3200,(R Z6819 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4768 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6030,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,Z7066,Z3427,Z3427⟩⟩,⟨⟨Z1095,(R Z4854 u72 72),Z1095,Z1095⟩,⟨Z1867,(R (R Z5573 u56 56) u120 120),Z1867,Z1867⟩,⟨(R Z2676 u120 120),(R Z6252 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3675,(R (R Z7247 u64 64) u92 92),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40174 ok40174)
