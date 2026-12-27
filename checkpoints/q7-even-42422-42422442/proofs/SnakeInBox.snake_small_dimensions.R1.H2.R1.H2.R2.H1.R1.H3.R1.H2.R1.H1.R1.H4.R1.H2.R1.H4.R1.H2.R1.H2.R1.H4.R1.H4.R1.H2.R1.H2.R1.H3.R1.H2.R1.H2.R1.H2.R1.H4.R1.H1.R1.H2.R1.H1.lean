import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s30825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 9371846803936382615596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1044949473161969744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1098960780235833366) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133315338247) (lf 11544059948) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384971431) (lf 123157516910646) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 7674728314962298044424) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753462198480) (lf 1062940778773020710) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95667176464522) (lf 15033172003) (lf 95667176464522) (lf 95667176464522)) (node (lf 135802102669463) (lf 828747552983023628) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1098955282677694476) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902529086) (lf 936849883469054008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1515669) (lf 7379472340983537303592) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 1130538757541249062) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 747678907909849108) (lf 15101305037) (lf 15101305037)) (node (lf 3457327) (lf 1099005860212703320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378440712) (lf 7379562416274619760686) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745223) (lf 1130537662458789992) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 108862657576996) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490266249) (lf 1144013272338382900) (lf 13490266249) (lf 13490266249)) (node (lf 12282388627) (lf 9371954901322555981888) (lf 12282388627) (lf 12282388627)) (node (lf 5033746447) (lf 140746615881736) (lf 5033746447) (lf 5033746447)) (node (lf 134706483601589) (lf 17181376568) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14026940559) (lf 8264898028930557345808) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558569) (lf 1130531059349127182) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 157234323701774) (lf 7822239234749645635624) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114341567) (lf 15973179502) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 8560181044298291658772) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 918841536031588368) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 7896026217641687826484) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 6124994647185017716744) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 891802892078989348) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167521805) (lf 963875884313002048) (lf 5167521805) (lf 5167521805)) (node (lf 99517816152213) (lf 8265105227498765598796) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 8559964867118130970636) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135805995245751) (lf 134154378182736) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704425491) (lf 6715425569931664982032) (lf 5704425491) (lf 5704425491)) (node (lf 12953526441) (lf 1130504671606538262) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 7305739393590442262542) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457297) (lf 1153051260133146692) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 7896161319033439420456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559293) (lf 1130531062167699512) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 7305649325995941199894) (lf 1990819) (lf 1990819)) (lf 3391821))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 117659824472116) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1153012773199069192) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 7231952430489609371686) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 13691543628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 1130511267736879112) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 828739303156154380) (lf 16309215443) (lf 16309215443)) (node (lf 7986683961) (lf 17181818990) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777044238822162438) (lf 9371810759746200797200) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 1130537657895387172) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1071934784022446094) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 1153049061244076102) (lf 3440927) (lf 3440927))) (node (node (lf 8412526040113556504708) (lf 9371756731943835041836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1130538759554515012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 7231952421693516349462) (lf 15638241445) (lf 15638241445)) (lf 3342681)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 9371864818334892130348) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 127553751547992) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 9003056025554968707094) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205152082650513412) (lf 819750800632234030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 109964048269376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1153029265873731592) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395719213236274) (lf 8781695105466144456742) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9346855575561) (lf 17046986878) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 137998105247756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653250196) (lf 9076842996352382992396) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445881521099733975230) (lf 9076734934150581715000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 7084333443002902364200) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 13154607172) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 127553281785876) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 1099008059235991640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 92369916026920) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 7527172397661583638574) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 1130538762775740532) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 129753378816036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 963877534855512118) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 112163608428616) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588686) (lf 1153049057083326472) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 134706416484532) (lf 127556503011396) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14026940553) (lf 6641602564839673528336) (lf 14026940553) (lf 14026940553)) (node (lf 4362543157) (lf 10403086356) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 7674593210272011567118) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 1153030369411907652) (lf 3449251) (lf 3449251))) (node (node (lf 15033958544) (lf 7379562412976084877352) (lf 15033958544) (lf 15033958544)) (node (lf 1144019871287656622) (lf 16510050422) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925349) (lf 9002947938064399990804) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 7822284277342989189172) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035269) (lf 6789140484234552836104) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 1098968476817227812) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167751181) (lf 12886237248) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025317) (lf 117661971955796) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 7674593209172499939340) (lf 15101206733) (lf 15101206733)) (node (lf 135805189939383) (lf 15838576728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981059645083369476) (lf 98965710602256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 1130531059885998102) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 9002839848374808018958) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 140754334187576) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 6789149499130388987926) (lf 7852597349) (lf 7852597349)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 7379562420672666271798) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 114358336749576) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936173) (lf 8560118003799113007142) (lf 17248936173) (lf 17248936173))) (node (node (lf 1140973575) (lf 963886879429279828) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508503) (lf 85221278679048) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 1153022669072302092) (lf 46734814781461) (lf 46734814781461)) (node (lf 7047159865) (lf 7674728341350577111096) (lf 7047159865) (lf 7047159865))) (node (node (lf 14429642887) (lf 109960827043856) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 828753601303609382) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1153049057485979662) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 1071971067906162768) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 1130517868967493702) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 9002839852772854530070) (lf 16443547845) (lf 16443547845)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 123156845821996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 138004682096728) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 6789149506826970382372) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520455) (lf 13087653934) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664227982) (lf 112163071557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 1153030365385375752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 108863999754296) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389073414974177288) (lf 6420223621556246741008) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 1130537656284774412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 7305577264003856629774) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249067201) (lf 1107986671322464312) (lf 17249067201) (lf 17249067201))) (node (node (lf 156136825651220) (lf 6715425583125804515368) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309039) (lf 13959913552) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 7674674278363839266836) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 140753998102616) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 783715955024183312) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 116559910174766) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7674476113383164837896) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 17181212708) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 8559928838321111941132) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 127556637229126) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 94567664025616) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974313) (lf 137998642118676) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 101164599672846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 1153035866970128452) (lf 3383707) (lf 3383707))) (node (node (lf 352291) (lf 9371810772940340330536) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 882806692436803640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1098959680724205588) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 774711505823563816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 7822320306140008218676) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 9002749773083725561864) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 1153055656032239652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743109) (lf 963880284506996808) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460757) (lf 9371954913417183887446) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206673) (lf 114358605185036) (lf 15101206673) (lf 15101206673)) (node (lf 1112522164304265398) (lf 2097240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925125) (lf 7822239221555506102288) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 1130538756467507222) (lf 1564861) (lf 1564861)) (node (lf 1558312547454173258) (lf 891790797451083790) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3293463) (lf 1153035867104346182) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130517868833275972) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 101165136543766) (lf 7315693637) (lf 7315693637)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 17180983304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936145) (lf 8560181054193896308774) (lf 17248936145) (lf 17248936145))) (node (node (lf 122891) (lf 14228414548) (lf 122891) (lf 122891)) (node (lf 93696104730989123407855654) (lf 1130534357481406472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 7674737324360576057356) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007731) (lf 9002893914660080746552) (lf 1007731) (lf 1007731))) (node (node (lf 963870385950048390) (lf 9371864802941729341456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 891803996086911014) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 675621313871790100) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8781695128555888640080) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 7822284272944942678060) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 1130531063107223622) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 7379517380278345973806) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 17181925464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9002758795676143108132) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 963869287243235380) (lf 13490004101) (lf 13490004101)) (node (lf 7717953587) (lf 116561118134336) (lf 7717953587) (lf 7717953587)) (node (lf 7449747527) (lf 9076734907762302648328) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 7379454313390888255504) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 9530466318) (lf 1515577) (lf 1515577)) (node (lf 12617969311018801217558) (lf 82472901722126) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3195139) (lf 9076843020541638803512) (lf 3195139) (lf 3195139))) (node (node (lf 157234323701774) (lf 8264952085320225423400) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341871) (lf 15570526312) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1153022669609173012) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 1153056760107286632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 139649654702126) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 6124958618387998687240) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 8707691955289546227748) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957195) (lf 918839888039215168) (lf 1140957195) (lf 1140957195)) (node (lf 93091568025198314593337380) (lf 123158724870216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 82472767504396) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 17181491270) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 7527055287578597376016) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 1130494776001740822) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 127552879132686) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 140750642413636) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 109962437656616) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 936849887965347896) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 9076843000750429503508) (lf 1990891) (lf 1990891)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 7305658325498614562824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943791) (lf 11140792358) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 1144024267454660680) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 10402988040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 135249326424076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913369) (lf 134156257230956) (lf 7986913369) (lf 7986913369))) (node (node (lf 954862087049461892) (lf 9371765723749927010320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 16845668388) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8560226076996030562318) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 140750776631366) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 7822230229749414133804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1130531062973005892) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 10067050518) (lf 6778560549) (lf 6778560549)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 954857689941966892) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 112162400469046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 8560117987306438590472) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248886993) (lf 8560226090190170095654) (lf 17248886993) (lf 17248886993))) (node (node (lf 96216999387271) (lf 14362632278) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 1130484879725854732) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 936825694213242892) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 891813887195267128) (lf 2089087) (lf 2089087))) (node (node (lf 1237129) (lf 9371909838938003128336) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 738671708655091732) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 1153055658985029712) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 9371810775139363586092) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 140750777180230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1153035863883120662) (lf 7449927751) (lf 7449927751)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 7822338316140471222316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 1130531063778312272) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1107967979624792086) (lf 16040927463) (lf 16040927463))) (node (node (lf 40134926016521) (lf 13087637548) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105872015) (lf 139650191573046) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 882780299661443080) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753462165712) (lf 1071947978161979430) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 95667176464518) (lf 15033720928) (lf 95667176464518) (lf 95667176464518)) (node (lf 100617327796375) (lf 1130504670935449612) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1107962482066653196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358953199) (lf 8560226100085774745656) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416360585) (lf 7527046293573482151976) (lf 12416360585) (lf 12416360585)) (node (lf 12685058221) (lf 12349300792) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 8560036929110215540756) (lf 14832804045) (lf 14832804045)) (node (lf 3506479) (lf 1108013059601662040) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 8265006131814288850990) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 1130538761970434152) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 114360215797796) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454313395251101828) (lf 864791194952532022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308953267) (lf 139650862661696) (lf 16308953267) (lf 16308953267)) (node (lf 7449698319) (lf 8707908112678497615880) (lf 7449698319) (lf 7449698319)) (node (lf 134705544077493) (lf 108864805060676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731940489) (lf 92368640737296) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 1130493676355878932) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 8560027918612425900046) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 891820484265033796) (lf 3326211) (lf 3326211))) (node (node (lf 1581201) (lf 8264961092519480180776) (lf 1581201) (lf 1581201)) (node (lf 12819292335) (lf 16846274670) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1153030366190682132) (lf 843811) (lf 843811)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 963859940119330832) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 7305586267904576503816) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726093) (lf 8560181053094384680996) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217707533) (lf 963877535526600768) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 117661435084876) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 90169349013516) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310323415) (lf 135253889826896) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3556941829) (lf 7084360451406527102992) (lf 3556941829) (lf 3556941829)) (node (lf 864792845495992488) (lf 1130512368188047382) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288981) (lf 7674674275065304383502) (lf 6510288981) (lf 6510288981)) (node (lf 3522833) (lf 9003083072441500418116) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559289) (lf 1130533261190987832) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 738672808166719510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))) (node (node (node (lf 4764917767) (lf 13087604776) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 101164197019656) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 7305739406784581795878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828891648401540) (lf 13690830915) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772796967) (lf 1130512367248523272) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 8560117989505461846028) (lf 14430134419) (lf 14430134419)) (node (lf 7852597337) (lf 135256305746036) (lf 7852597337) (lf 7852597337))) (node (node (lf 12282159251) (lf 7822320286348798918672) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 1130538757407031332) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1098956382189322254) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 1153055658313941062) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 140750642962500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7674674279463350894614) (lf 16443613413) (lf 16443613413)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7896161321232462676012) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 138004279394392) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 9076843001849941131286) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205152083120300038) (lf 864786796906020910) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260774) (lf 9371846814931498893376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 7674737322161552801800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 9003056034351061729318) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 17046683715) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 1044920335097200652) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1153049057351761932) (lf 1761367) (lf 1761367)) (node (lf 9445881521099197104318) (lf 1044936275599753272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 7379481348182792060968) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 16845930564) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 134150351650836) (lf 17114587351) (lf 17114587351)) (node (lf 3408183) (lf 140753326932056) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 123156241842243) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 109962840309806) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 76974940848136) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 130852890460196) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 1008906383028650038) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 9371864833728054919240) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1153055654153191432) (lf 1712209) (lf 1712209)) (node (lf 1103514964915290292) (lf 17181474884) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 6715389541134645952528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825639465) (lf 828747553519894548) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 747675609374965774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 936856480538820676) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 7822284270745919422504) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 16846340214) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1044916484390453268) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 8265006135112823734324) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 738665111585325064) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 8707908128071660404772) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743115) (lf 12885450816) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 123159530176596) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 747674509863337996) (lf 14027432081) (lf 14027432081)) (node (lf 1144050111280365782) (lf 15972810840) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12147925139) (lf 9371756716550672252944) (lf 12147925139) (lf 12147925139)) (node (lf 1007679) (lf 1071941933532561430) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 1153022669206519822) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 8781587036667273412678) (lf 3162391) (lf 3162391))) (node (node (lf 125905692598437) (lf 9371954888128416448552) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 891820488761327684) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 7305658333195195957270) (lf 7047258181) (lf 7047258181)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 7527136373262611120182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 9127526408) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960209) (lf 9002839861568947552294) (lf 16040960209) (lf 16040960209))) (node (node (lf 3154255887) (lf 963886881576763476) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 137997836812296) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 7305793435686459179020) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862825528) (lf 882806687940509752) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429905047) (lf 9371846788543219826704) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 1130504672680280102) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1153055654555844622) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 1098992666073038928) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120682653817520134) (lf 9371765739143089799212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 108862053744710) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1153029266813255702) (lf 16443547813) (lf 16443547813)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 9371954890327439704108) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 138005084799064) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7305658340891777351716) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 1144009973803499566) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 9371864829330008408128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 936823495189987336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 114361557975096) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250851340) (lf 6641584550441164013584) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 1130538755796418572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 666610816082149390) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248821441) (lf 140749837107256) (lf 17248821441) (lf 17248821441))) (node (node (lf 156136825651212) (lf 7084360464600666636328) (lf 156136825651212) (lf 156136825651212)) (node (lf 516151) (lf 16846028880) (lf 516151) (lf 516151)) (node (lf 193520556802136) (lf 828743701202665492) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391803) (lf 1153051262549065832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 117659421818926) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 630578720528236552) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 7231952429390097743908) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 1144014371850010678) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 9371900862525073948744) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 81373255860236) (lf 6510223433) (lf 6510223433)) (node (lf 8523800691) (lf 129755660517446) (lf 8523800691) (lf 8523800691))) (node (node (lf 5570224147) (lf 9371720687753653223440) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 1130531059751780372) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 108861181181966) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 1044942872669519940) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 7527172394363048755240) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 1130511270958104632) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 140747421188116) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 1105927) (lf 878296496611885096) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 109963242962996) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 1153011673687425032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 13423108168) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 139652339056726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 9395961868) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144050110474928310) (lf 134155988795496) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14295408773) (lf 7896026197850478526480) (lf 14295408773) (lf 14295408773)) (node (lf 1548467) (lf 747687708499165220) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 8560181040999756775438) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 1044943972181147718) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7084360466799689891884) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 107762542116932) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 107762206408726) (lf 7315693605) (lf 7315693605)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 900827139401121836) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 9371810780636921724982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 7231952413996934955016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919785) (lf 9002902911963730853926) (lf 17248919785) (lf 17248919785))) (node (node (lf 122887) (lf 14227767363) (lf 122887) (lf 122887)) (node (lf 93696104730989123407855638) (lf 1130537656016338952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 891789697939456012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 9076680890955053170744) (lf 2089211) (lf 2089211))) (node (node (lf 1237141) (lf 116557896908816) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 1130512369261789222) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8559964871516177481748) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 9003056057440805912656) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 7896071249239915102252) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 1071965573368102982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 9002902903167637831702) (lf 7449944167) (lf 7449944167)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 7527091332868290822190) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 1130533264412213352) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274537) (lf 1153012775078117412) (lf 7047274537) (lf 7047274537))) (node (node (lf 11342585993) (lf 12080930868) (lf 11342585993) (lf 11342585993)) (node (lf 12282405043) (lf 8265105220901695832128) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1153035862943596552) (lf 5436399631) (lf 5436399631)) (node (lf 7852679221) (lf 130854232637496) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697059469) (lf 7527028265980833103888) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558581) (lf 16845488142) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788950) (lf 7674521152677973508110) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847))) (node (node (lf 19193315342) (lf 98967321215016) (lf 19193315342) (lf 19193315342)) (node (lf 1040447) (lf 16846225512) (lf 1040447) (lf 1040447)) (node (lf 15101305041) (lf 7674728321559367811092) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 1153056760912593012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 900809545336029200) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 7379517383576880857140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 78074452492296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 9002839860469435924516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020005387) (lf 918841539252813888) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 9371954905720602493000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 7305586270103599759372) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975031351) (lf 13959364688) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 7822203192758487072784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 10403102742) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 134149948997646) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 8707908145663846449220) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9371846801737359360040) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 1130517868027969592) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 1153049057888632852) (lf 1925315) (lf 1925315)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 864783491727163427) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 747672310840082440) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718439) (lf 127554489745446) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 1144024269602144328) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 16845438984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 17181016076) (lf 14430150867) (lf 14430150867)) (node (lf 7986913337) (lf 135255768875116) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1130504672546062372) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 9076734911060837531662) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 8781695123058330501190) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113757855906) (lf 7896017206044386557996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 42336097181701) (lf 1071964471708991556) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 127553416003606) (lf 15906709733) (lf 15906709733)) (lf 3178841))) (node (node (node (lf 7305658333200028598407) (lf 963864889196724268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 116560447045686) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 8707691939896383438856) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144976) (lf 8707800042780114944038) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 783705509597364358) (lf 14362001475) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091751) (lf 738675560435449868) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 8560226075896518934540) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832141422) (lf 8560181064089500958776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1515671) (lf 123154966773776) (lf 1515671) (lf 1515671)) (node (lf 499765) (lf 1071947981182058534) (lf 499765) (lf 499765)) (node (lf 761941) (lf 8560027921910960783380) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 1153056758496673872) (lf 3457321) (lf 3457321))) (node (node (lf 127005875364007) (lf 7527172396562072010796) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 140754334302278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1044917583902081046) (lf 7449927719) (lf 7449927719)) (lf 3195235))))) (node (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1130537660848177232) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 140747555405846) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205138888510980100) (lf 1144008874291871788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 7527172407557188288576) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 8560172030501967134728) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753327947984) (lf 1098969576328855590) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 95667109314694) (lf 15033172035) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 891797947766325260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 140746884317196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099734106334) (lf 8707800052675719594040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1515657) (lf 8264916056523206393896) (lf 1515657) (lf 1515657)) (node (lf 105565801316524) (lf 12349038648) (lf 105565801316524) (lf 105565801316524)) (node (lf 123160135106764) (lf 9002758786880050085908) (lf 123160135106764) (lf 123160135106764)) (node (lf 3391797) (lf 140753058463832) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 105564793733166) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1130537662727225452) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 11006574628) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 900819985864613942) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 7822338331533634011208) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 9003056017858387312648) (lf 7449665551) (lf 7449665551)) (node (lf 134706416615636) (lf 114362363281476) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114908697043081) (lf 9371702673355143708688) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655849) (lf 747682760227078164) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 1843345) (lf 100066832859176) (lf 1843345) (lf 1843345)) (node (lf 17114325175) (lf 16375832692) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 936830092259754004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 7379562419573154644020) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 6125057697579801018376) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 1044925280483475492) (lf 15906726061) (lf 15906726061))) (node (node (lf 3020005381) (lf 1008911880586788928) (lf 3020005381) (lf 3020005381)) (node (lf 103916265447589) (lf 123158993305676) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 9002749775282748817420) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 17181573200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5704425477) (lf 7527082309176361648144) (lf 5704425477) (lf 5704425477)) (node (lf 516157) (lf 85222218203158) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 828740402667782158) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 1153055658179723332) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044026257412) (lf 9371900844932887904296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1130537659237564472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8560027923010472411158) (lf 1876069) (lf 1876069)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 1144006675268616232) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 9371954894725486215220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 107761266884616) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 7674674288259443916838) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 936833943771676680) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 8707691942095406694412) (lf 16309182611) (lf 16309182611)) (node (lf 7852597305) (lf 17181868148) (lf 7852597305) (lf 7852597305))) (node (node (lf 14429642899) (lf 7896107262643771342864) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 11141341222) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 140747018534926) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1044949469739286608) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 7527091331768779194412) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 140754334285892) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 828744800714293270) (lf 15906676933) (lf 15906676933)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 116559775957036) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 138004547862616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1153055655092715542) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205152083120300036) (lf 900827139535339566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071952929991475342) (lf 7822338327135587500096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 891787498916200456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 1153049059096592422) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 17047249022) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 1153055654421626892) (lf 65426915254343) (lf 65426915254343)) (node (lf 9408965512754617893054) (lf 1071957873766629432) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 156134677839884) (lf 8264925063722461151272) (lf 156134677839884) (lf 156134677839884)) (node (lf 532543) (lf 13288824902) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1108019656671527000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 756694357259911184) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 9371846805035894243374) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 6789032397843495747592) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 134151425392676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 7896161336625625464904) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 78074720927756) (lf 5436448841) (lf 5436448841)) (node (lf 1103514964915290292) (lf 114362497499206) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 7084324422609508073488) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 1130504671472320532) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 8560036925811680657422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 8265006128515753967656) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 2097307) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062930883168370708) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 9003056033251550101540) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787531) (lf 1144019869408149568) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 101164465455116) (lf 15101206729) (lf 15101206729)) (node (lf 1144050111280365750) (lf 16375513176) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14295408787) (lf 7084369458605781860368) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 1130537656955863062) (lf 417835) (lf 417835)) (node (lf 761931) (lf 9002893891570336563214) (lf 761931) (lf 761931)) (node (lf 3211543) (lf 9002947965552190685254) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063557) (lf 139649252048936) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 1130512371275055172) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 747680007421476886) (lf 7047258149) (lf 7047258149)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 7822284278442500816950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 127552476479496) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 1153029267886997542) (lf 17248936169) (lf 17248936169))) (node (node (lf 139279) (lf 1008922875703066708) (lf 139279) (lf 139279)) (node (lf 65424633159703) (lf 1044920334828765192) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 882782498684698636) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338057388088) (lf 8707746009480191049784) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118209782145171) (lf 8265060158517142978576) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 882796796832153638) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 82473304375316) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 1107999865461997648) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952352403462) (lf 7379562415175108132908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 138001997561926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7674737329858134196246) (lf 15369543845) (lf 15369543845)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 139649520484396) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 138005219033176) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 747687704002871332) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 864790095440904244) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 8560226073697495678984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 12348751928) (lf 16309182643) (lf 16309182643))) (node (node (lf 1225023080250834952) (lf 6715371526736136437776) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651826838) (lf 747682759824424974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 8559955861018387841038) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304291655872) (lf 8707908139066776682552) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1279072875734794252) (lf 7527082322370501181480) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341879) (lf 1269848) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 8560117993903508357140) (lf 193520556802128) (lf 193520556802128)) (node (lf 3506491) (lf 9076897090125446414440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 123156980039726) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 8559919828922833928200) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 828752497295687716) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 1144021519950659638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 8265105225299742343240) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 666609716570521612) (lf 5436416017) (lf 5436416017)) (node (lf 8523800663) (lf 134153707094086) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 1130533258775068692) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 114358739402766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 1062957271447437380) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 7822320299542938452008) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 891813891691561016) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 8707908119275567382548) (lf 1892547) (lf 1892547)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 783718705078321192) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 9371846808334429126708) (lf 15771984011) (lf 15771984011)) (node (lf 8560226109437932765320) (lf 91268592222216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735087) (lf 108862791794726) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 130851279847436) (lf 1728595) (lf 1728595)) (node (lf 9372058511608756486326) (lf 135255500439656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14295670933) (lf 8264961079325340647440) (lf 14295670933) (lf 14295670933)) (node (lf 1548459) (lf 1130494776941264932) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1153030365788028942) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 1071965570348023878) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565637) (lf 7379508371979579588652) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 138001863344196) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7674674271766769500168) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 1153030367398641702) (lf 15906709713) (lf 15906709713))) (node (node (lf 385039) (lf 14228676692) (lf 385039) (lf 385039)) (node (lf 93696104703966975552176150) (lf 1130538755527983112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 8560181039900245147660) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056435) (lf 1153029269094957112) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 9371900831738748370960) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 91269867700262) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 6125057704176870785044) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 9076843033735778336848) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 8265006130714777223212) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 1130534361642156102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 936831191771381782) (lf 7047274567) (lf 7047274567)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 7896026214343152943150) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874311) (lf 1130534363923857512) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 101166076067876) (lf 7047028777) (lf 7047028777))) (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 1044909887320686600) (lf 7449747471) (lf 7449747471)) (node (lf 7852564533) (lf 134152767569976) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956873) (lf 7822176171160722800656) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 828747553117241358) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713690646) (lf 675618015336906766) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3260675) (lf 9076897063737167347768) (lf 3260675) (lf 3260675))) (node (node (lf 19193643030) (lf 7084369471799921393704) (lf 19193643030) (lf 19193643030)) (node (lf 12953575607) (lf 15838961772) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1153029266679037972) (lf 17248821469) (lf 17248821469)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 900827137522073616) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 7527091336166825705524) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 6789041405042750504968) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 9076626836764408348708) (lf 1941613) (lf 1941613))) (node (node (lf 5167489035) (lf 954868685058244672) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593222676) (lf 139651399532616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395921) (lf 7674521151578461880332) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310421719) (lf 127557308317776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 95667175669776) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 16845553686) (lf 12953526453) (lf 12953526453)) (node (lf 6510288983) (lf 17181032462) (lf 6510288983) (lf 6510288983)) (node (lf 3375377) (lf 9003056050843736145988) (lf 3375377) (lf 3375377))) (node (node (lf 1351717) (lf 7822338313941447966760) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 101165472350264) (lf 17248559295) (lf 17248559295)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 900812295390167080) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 9371864822732938641460) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 630859) (lf 8560036922513145774088) (lf 630859) (lf 630859)) (node (lf 16040911023) (lf 135251071254566) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 1008918477656555596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 1130504670667014152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 7231952416195958210572) (lf 16309199059) (lf 16309199059)) (node (lf 7986815065) (lf 17181802604) (lf 7986815065) (lf 7986815065))) (node (node (lf 3691175955) (lf 7822284257551779889168) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 1130512369127571492) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1044913185855569934) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 9003056051943247773766) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 8264952087519248678956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 1130534361507938372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 135249997512726) (lf 16443580645) (lf 16443580645)) (lf 3211609))) (node (node (node (lf 1122313) (lf 1008900885470511148) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 9371900852629469298742) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 1153022668803866632) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753462198504) (lf 8781587019075087368230) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79174434898054) (lf 14362894422) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107859607) (lf 10403020812) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1044912086343942156) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884832141374) (lf 9002902921859335503928) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416376969) (lf 9371954874934276915216) (lf 12416376969) (lf 12416376969)) (node (lf 499757) (lf 1130534359494672422) (lf 499757) (lf 499757)) (node (lf 761933) (lf 6789149498030877360148) (lf 761933) (lf 761933)) (node (lf 3391789) (lf 1062977062656868440) (lf 3391789) (lf 3391789))) (node (node (lf 6715398561535624495238) (lf 7822320301741961707564) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 114359611883600) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1062931982679998486) (lf 7986798663) (lf 7986798663)) (lf 3342691))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 1130538760359821392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 8707908120375079010326) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605864921497911300) (lf 810743601377476654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 7822320312737077985344) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 9002893888271801679880) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896979) (lf 140748629147686) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 85221547114508) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 9003056020057410568204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099734106302) (lf 9002947957855609290808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101165137297544) (lf 94569274638376) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 16845832248) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 101165002326036) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 1071986461069115480) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 9371810776238875213870) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 1130537662861443182) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 127554355527716) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 963870386754863158) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7896125307828606435400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504246260973486094) (lf 9076842994153359736840) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 134706416615604) (lf 13154058308) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14026940557) (lf 6420241635954756255760) (lf 14026940557) (lf 14026940557)) (node (lf 35737953542185) (lf 1130494775867523092) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 6789149494732342476814) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479))) (node (node (lf 1843393) (lf 9371765736944066543656) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 16846323828) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 8560226080294565445652) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (node (lf 3154468875) (lf 7527136372163099492404) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 90169080578056) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1062939679261392932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489029) (lf 12885426211) (lf 5167489029) (lf 5167489029)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 91268860657676) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310192311) (lf 15570108504) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704687637) (lf 7822230214356251344912) (lf 5704687637) (lf 5704687637)) (node (lf 1007677) (lf 137998776336406) (lf 1007677) (lf 1007677)) (node (lf 6510288969) (lf 8560117990604973473806) (lf 6510288969) (lf 6510288969)) (node (lf 3195157) (lf 936857580050448454) (lf 3195157) (lf 3195157))) (node (node (lf 99517413531813) (lf 9371909852132142661672) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1130538758749208632) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 91269531746326) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 108860778528776) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 828753596807315494) (lf 16040960233) (lf 16040960233))) (node (node (lf 1140973579) (lf 1144026468625399884) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508519) (lf 1130517864806744072) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9002839847275296391180) (lf 1744981) (lf 1744981)) (node (lf 7852466233) (lf 7305793459875714990136) (lf 7852466233) (lf 7852466233))) (node (node (lf 12282159239) (lf 8265042144118633463824) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 16845684774) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 9003056021156922195982) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 1062963868517204048) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553314) (lf 7822239236948668891180) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 936857584546742342) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8560117995003019984918) (lf 15906676901) (lf 15906676901)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 117659287601196) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 130852286480472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 11677491246) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 8265060184905422045248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 8560181037701221892104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 107764488110136) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 6346436645261274316816) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 1071941932861472780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 81373390077966) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067233) (lf 1098979471933505592) (lf 17249067233) (lf 17249067233))) (node (node (lf 156136825323532) (lf 9371729708147047514152) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 16845946950) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 7231952420594004721684) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473719) (lf 140753863868504) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 774708755769425936) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 112161863598126) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 7305541231908302716936) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 135250937036836) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 8265096218100487585864) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 6789041407241773760524) (lf 6510223437) (lf 6510223437)) (node (lf 134705476960436) (lf 13288276038) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1543675923) (lf 7527046280379342618640) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1130511268542185492) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 8781397854696597929998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 9002947964452679057476) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 105564391079976) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 2097403) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1071938082557329428) (lf 1876131) (lf 1876131)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 7527172400960118521908) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 8707601867903835865096) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 1153049058962374692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 918844288233209928) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 123159664394326) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 108861046964236) (lf 14027399313) (lf 14027399313)) (node (lf 1144050111280234678) (lf 16509747288) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 117110136283283) (lf 7527091316375616405520) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751533025017898) (lf 1107970730551590934) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 7674737325460087685134) (lf 680011) (lf 680011)) (node (lf 3277079) (lf 9076734941847163109446) (lf 3277079) (lf 3277079))) (node (node (lf 125906229469349) (lf 95669054717996) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 936856485035114564) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 8560036930209727168534) (lf 7852630117) (lf 7852630117)) (lf 3342675))) (node (node (node (lf 10134610055) (lf 864785690750451747) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 8265006136212335362102) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 134149546344456) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 891803991590617126) (lf 16040927441) (lf 16040927441))) (node (node (lf 3154255887) (lf 1008922877850550356) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 1130531058946473992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 8560172032700990390284) (lf 64327403610133) (lf 64327403610133)) (node (lf 1040507) (lf 8781532985775163473976) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145159) (lf 112159850332176) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 1130511269750145062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 7305586274501646270484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 140751447720016) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 7527136367765052981292) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 1044943975603830854) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 891795195497594902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 98967723868206) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 17181139032) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520453) (lf 954862087988478004) (lf 11342520453) (lf 11342520453)) (node (lf 3691421747) (lf 8265096213702441074752) (lf 3691421747) (lf 3691421747)) (node (lf 5436432455) (lf 9002947931467330224136) (lf 5436432455) (lf 5436432455)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 10403037198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788998) (lf 9002677718788222386190) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 9003056044246666379320) (lf 3162371) (lf 3162371))) (node (node (lf 4228046863) (lf 7822230227550390878248) (lf 4228046863) (lf 4228046863)) (node (lf 516143) (lf 2056280) (lf 516143) (lf 516143)) (node (lf 15101321425) (lf 9002839851673342902292) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 1153055660595642472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 9371954891426951331886) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 6051171642093026263048) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 900827140743299136) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 117661166649416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 8559955859918876213260) (lf 6510223377) (lf 6510223377)) (node (lf 8523800631) (lf 135253218738246) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1130537656821645332) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9530179598) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 1098986069003272260) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 7896107275837910876200) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 1130512370469748792) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 9003056024455457079316) (lf 1892515) (lf 1892515)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 878297596123529256) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 7896125296833490157620) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 6789149491433807593480) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 114360350015526) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1269883) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 134149814779916) (lf 5839167571) (lf 5839167571)) (node (lf 7986913385) (lf 17181769832) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283269) (lf 100065222246416) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 11007123492) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 936826793724870670) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 1098987168514900038) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 7527082324569524437036) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 114359276273686) (lf 7852564517) (lf 7852564517)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 918841537910636588) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 9371846809433940754486) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 828737104132898824) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 936839987864404006) (lf 17248919761) (lf 17248919761))) (node (node (lf 96216999387275) (lf 1008923977362178134) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 140754333794312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 9076689873965052117004) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 7674737348549831868472) (lf 2056427) (lf 2056427))) (node (node (lf 12416376981) (lf 117657408552976) (lf 12416376981) (lf 12416376981)) (node (lf 532541) (lf 137999850078246) (lf 532541) (lf 532541)) (node (lf 794717) (lf 90169885884436) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 9076897076931306881104) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 1130538759688732742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 9076734915458884042774) (lf 7047274535) (lf 7047274535)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440740) (lf 100067235512366) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 1099005860682563688) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 107763145932836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 13087703092) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1098953083654438920) (lf 7449698375) (lf 7449698375)) (node (lf 7852433461) (lf 135252279214136) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059465) (lf 7895963147455695224848) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 936833944174329870) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 6125057700878335901710) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 1153055657374416952) (lf 3293443) (lf 3293443))) (node (node (lf 19193643022) (lf 7379517376979811090472) (lf 19193643022) (lf 19193643022)) (node (lf 12953575599) (lf 16846258284) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 891794095985967124) (lf 17248821457) (lf 17248821457)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 918823943845543952) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 7822239241346715402292) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 8559928836122088685576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933196) (lf 1153022670682914852) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3020038157) (lf 954870336271843392) (lf 3020038157) (lf 3020038157)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 675616915825278988) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310421687) (lf 129756331606096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3556941843) (lf 9371729694952907980816) (lf 3556941843) (lf 3556941843)) (node (lf 12416622761) (lf 828747553654112278) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 7231952417295469838350) (lf 5973401673) (lf 5973401673)) (node (lf 3408145) (lf 1153049061109858372) (lf 3408145) (lf 3408145))) (node (node (lf 29140078370853) (lf 112161460944936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 138001058037816) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851)) (lf 3457353))) (node (node (node (lf 2617368583) (lf 900827139132686376) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 116560312827956) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 9002758780282980319240) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 17181229094) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401546) (lf 13690830883) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424645268) (lf 882790748243132424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 7674674273965792755724) (lf 14295916691) (lf 14295916691)) (node (lf 7986815033) (lf 134156391448686) (lf 7986815033) (lf 7986815033))) (node (node (lf 5838921751) (lf 105562780467216) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 1130534359360454692) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 1062927584633487374) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 9076843028238220197958) (lf 3408159) (lf 3408159))) (node (node (lf 8412526037914533249156) (lf 98967589650476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1130537660042870852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 17181098006) (lf 15638241477) (lf 15638241477)) (lf 3277145))) (node (node (node (lf 22541129293831) (lf 1008913530458210348) (lf 22541129293831) (lf 22541129293831)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 7305793433487435923464) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 1044926379995103270) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 783705509597364358) (lf 1144031964036055126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 16845471756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1062926485121859596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884832075838) (lf 1153030368606601272) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1220745) (lf 139647641436176) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 1130537658029604902) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 7305658332095684329492) (lf 15101305045) (lf 15101305045)) (node (lf 3359023) (lf 1071984262045827160) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707362447522) (lf 109962706092076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839069255) (lf 138002668650576) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1071939182068957206) (lf 7986798631) (lf 7986798631)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p30825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac39c431386260d6c18a50c18bba18b2832c1ad20c942fe352829f0d5142f60d790bb8bee01840f5440787a2101a85cc1af025e0b940f581610eeb1dd485bc8070e9d0b7e039840a85b70b7c1a982daa16b3e8c0ce4ff180f23fc2859ca4d06e60dd44ef50b1836a011c0ec46af871a415a354c6af0b561aa2857c69f153142b62f681e0a15713dc2b750a981520362853c68b0d4d429634585e90d4d428e332867e9a930e8c1864d478b820092673d0a71a8d338e85190a9214a3d92670cd0719c2338c3718ce69a8f35146a386e31a9142a68518f02a14f429c37486e51ac5429e6ae86e71acd42963738f729a0f341c68086e519f9341e37486e71a0d07060d6803304b60702851d0a31ed61b9478050a38dd21b8c78350a18d16425a84fc0a901f542763798714a1373f641b78693054d1b4e34586aa8d9f1b3c2d986d2a13306dc102c6130409209e1cf900690230f3c2bf858107f51e5e413834f0f4e1e5a3c6c8110f19425e30587030d9942561358273049a036a849c6cd0d960c2c2964301860214b2848c0a901b5423e0c580daa11b137434b508b815203f2844c1b9049a0092843c2e703d53e3600d85c29e3b3c7437286e31e213c7678e86e91f1942161e480650801420e14d836e8db71b6c36c8f0aa10306dc30785c2a0ff040c399507d92921a7c4b9507b902e1cd283cc1030ffd1ed63da88150e6541de5d386d7175541d61258288a0e72f141578b36a0e3010c1fc506f8b861bd4348856e901f06b47f681c48e531ca440743df878e0f7a836c8150f6941ae173899ea0d306b40e0468d8dea1a32833c3c70b9610a41ef468d8d1a15ba832c2af0b9a00dc0e15063849602bc07d40e388ba15d423840df81be003c0714113897a044a82bd0570b2541862c183e50919417e379858b0d8e1c2282ec39701ea067a82dc6ef0d6a1bea82cc59520af0ecc82ac7f50fee1e8a829c3a10e15146e28d90518fae1d82827c1b5008217ac164822f03bd413602683f48e37007c00c80fc8e33002c38d871888ef18dc23240dd815a11dc06e440f80ee103a824c5950dfe411e40d87ec881f0f442948611081d405629490489d870e9c3864ddb8bbe0fca6e9c1b705fa08ac1014d6d8b9a0702002cec300ae001402d8dd481030e9438340059d86043c02b8dd700b2001476180571b8d001630a8ec300ae016402d8053202a1dbc21e8ddb1bb2374c7618057036e01fc04080530dd21b746e88ddd05fe080c00281811ad93b0e087805b1d86411c75644f989ea13e42b7504b8b1a06a2824c30b2055411e761805b02f63a4475786e91d6219e475c5045815e09fc07d504385460dba820c583092140e614d830e9d8705ec761810f00b2014c72b8e531cb21dbc3748e5a9e1340e47808f030dba3c2281cd0391eca1b847ba50398dd21b7c7b64ec3a072043c761503f87a205ac207470d8de61c3281ec3ab035140e6029861507a2103c29480530ede05ec76aced520723a5481dc6df1d9d40e636e86e91d3d40de1e781b5009e009281ac4db0add40ce2f2848507e540c62f2848507f51d1e40b8746a05f0dfc0d4502d8bda013c1fb47b18fd61ec23b4c8170ed140ae34586d08edf110c390c607204d001e09a836e800b172c0038005000213b437483e11ba21ec411187211b7e1db405f81c08e4b1c943b740b5831602d2761c05700b2016c0298ead1bae395c1e8817b0c2a3b0c74947df900e1f7a814c0b101f940868108b969dab3a5c76386e11da910261e88408a04f0f4420550159baa0f4480a50258c1a18541455023820e06a2809c3d12025408636e8baaa03f0724012501d86aa0a3a761c40f0a523aec3708ec2a017007c0b8475da0161d7280dc653051d406625388238e561d8a398c7310eb91f1e41187c6a02f1bcc102860f0c261c3280acdd51b8e404e30a840aa023184c101500f836e0812806c7110789402e40e87eca01305340a98024a00f092c14750058b061402801c3d1081d40061e88615081d3ffe0db861504093ff63888a9e9ff7136c28347c5903a1f123a4c8070e91201640688049ff31a2c3524ff78c9a28427fac7870a913fce40b87aa9fe3185410147d5903a1f527f7cfc70fdd1cae39587c68efb20643be47318e621fb42ca47d98fee1f623ebc7290fad3fb63d887eb0ed93fae1c08fd68f0f1eac40b87dc8eaf1e1c40887568eab1fbc393c7270eaa0642383c6f30e0d3fa63d5881710013f9e0c580fc9fcb0e3c1cc8a209fc7092c1454fe18496193c0e5826a9fbf169c3664fdd8c161b327edc31706c60a4a7ecc1b903760dba7ebc24b04dd3f561948a548ee31dc440a87a89fa711842b74fd186aa0a2a7e7c0670146003c07e4fcd80de03f27e5c72b0e82044a7e4c79d1f8f20643aa4fc5838e0e0c1344fc38f3a1e1640c87849f830f4c1ea856e9f7f135c28d4fbd85363ee27ddc0ed1f593ee6125838306dd3ede2f483f8820720543b841018202005c0814fb58f360eba7d9c8270f4b0ebc397c72f0f49208e40488228f0320243c0477f903a1dfa7d8c4db0a053ebe03380fc9f5b0e341d98fab833e3ea63cd8fa7903a1d727d2c19f1f4720943b2c7f70ec9206e40e881a8eb30e0c135472d903620743cd43b786ee0ecc05f87a303261cb43ac43b5876e0d141da4fa18aee0ddc0c84f9f871a06727cec45f0915) (ReplayFast.packedGroup 6 0x42a608c90a8a3630b1c0ef51af80ee1c828d6c5d907bd468e2fd80290212468a80bc5d9202d46ae0aa82d8a353117c31d51a785360c423b5c76b029146962fd8059021a468e13b808720fe07a28d0c43f07ed467e30a8200a33b0f7c7f4cfe90c3d466e2f581dea3330a6c1d18310a32f154c29751958b4e409a8c9c3831fad464606a848ea31f059409d518d846601040359184a31717840ee518989da0f828c3c50f083610028c2c6090bc2460e101820103be3ef40ee51818bda077a8bfc35d04dd45f62f681dc881701b4205517b825e029c01891278792449c8895179808207628bbc06d0e4145d6036844701451dae3a4876aa2e7010c22680a2892b01641099114891f123c2ab8494a2e3193433f516f850e183c807516d850e201a8b5c8011fe612c4833511380c6444a8b4c7ed0b25459e2c987950fdd459628781791b7d458e14d82d4a2c3184c100515f84a6170a8aec46920cd456e2f283faa1d7018487551598afe14028abc68b223545562c0848aa2a7053c09d4815806a20528a8c3c506a60c322eac5d507c1453e71285111c5d4536021914b8bbe0fda8a4c6050c59451e3dc90b721a1451605680daa28708b403580a2a2831814880513d836e183c1018025054204ea404c8091c3944c63e587aca1fb13f47db50c780da1022849c46101693f6e1d18fdaa02f11ac1ef4d6d8216330a40ec5cb0c3d206640b90d4902b11ac833480d8bca0fda405c55d0a05202671382111c1d201e30782008ffb1d24005440d8c2a10323fbc60708191fd630990928fd7019487e47e9836e405a3f3c3cf22791f961e790c68db71b5c36d47e3835a35b2071c4af01c507160d681c4838706b40e143dd878e0f721f1c3c707c507b60d781ec88030f2420041e9835e07a20f3c1af03cd1c0637787008dfb1bbc37e46fb8dde1bea37fc6ef0dfd1e9e21691308eb71e9c3ad47438f4e1d0a3ccc7f70fe91c8e3cc87228e771e6439d471f8fd61c7a3ddc7eb0f751d463f587508f8720243e147bf90121efa3bdc8090ef51d0640487408f2b20643ca471d90321c723e0c8190f811a2640e86888f9b20743e64789903a1e223c9c8070f251f2e40687ca8e2f205438b468990161a222d2c7fd0b4915463f485508f9f1f9c2a847cd8fc615423cac7e50aa113663e784d88f271f3426c434f8f2a0d3a38ec793069d002e38e800a8e2f1c5c005471f8e3e002a391c723001544fe3068406a1ab019486a50e58846439216fc3d105bd42b60da90aca11b1bd484641c18ba6070223bc3d308ed419610b9064a09b0f3c82650538de6414a819c3cf206540c61e790309bb70f3c6ed504580e2411209dc18902751a5e37a86968e0b1bcc38247098de61c22385c6f30e1508060db820083ff06dc0ff446587a611920f0c1b503c1077e0da81de83b706d40ed41dd836a07720fec1b703f90fd61e783f487f70f3c1fd463b8dee18ea206c3d108190a9e0dd82a683b306d40ec43f7879e0fda1f9c3cf07e5404603a9010a21318448844dd380ea374a82fc3a520bd3ffe03c8ffea05b0f3c816513d89020fda89dc36306ba0c3a89cc9150d6e2492139c4db0a5509b6136835504e544de2209026a17701840d790d10eea42ea862c42d218944d63089026a26701b4813513180724312897c60d204d17f62f285fc9f7b0e8c7de512d80d608a486f47798f321de2875c21121d544ae2308490a2530be41b7511b8c16446a83cd0790c3d40460db830b2021449e38c87b6a1bf06dc86f51258bd23fe427390a505520522862c3c70b964312891c02f011144867e483aca2270f24889511f8c260bfc815511d803e056209bc1370add42ae27d90aa87c30f1c1f041eb835e07aa875c1af0bee43aa88dc7030d9544660848086840b01d40db830b0409445e2f18ff88e9f015c88a874f21a144460db9110a22b00ac04451138a1e10027f8c1b705fe3fc2888c2fd1fe1443e056856ea21b01cc80145ff8bd217fa86fc61321bd442e03c9000a1d31494874510987a201dc294840ca173018485c51078b06140a3c8c81d0f220d3a3a7c74f100e1cda882c12f09da00e40a4510387060b72880c68b0d9543f628790fca1ff0acc2788148a1fb0f24107860121fa0b9486a440b87a2181c223840a8a1306dc7f845058a0a1554284408b80ca022a1fcc3cf07f143f640b8400a1f715942af852aa1f30d8c14450f786aa0a2287ac609045a43ce2269086a1e305843d4874b902a1d2a875c2e503d517f61e7804921d5022e2fe8817035e022a320c62f0c8143be349836ea1db142c36750d1825e058240bd0d10f751eae3d588170e6a0222875c48907ed121e243847b0add43a628f856ea1cf011406d50e580b617f2871c30506120dba3fdc8170ff61692101c1b704054386303843f210f177c31645ff89fa0b2c355408d835e0164045c5ff210d000604580010119437e17f8202a1bb0f1c01783e0a1b73f1c3af50d984a60dba83dd07b0f55435e01790caa1ab06bc30081ea9ba718246e945fd879217f42868400a1a701340c350d18fd61dda867c55f091543362dc8664a1970f1c2ea84eb07c141c61e8844120e114ce15486aa8a6314c42ae8532a02701e480950c989b614ba863c68b0bd2170a862c4ed07c1430e86181609f6f0f3c7db50bd85da42f2861d0b70f711ce64018089062b)) (q (ReplayFast.packedGroup 6 0x9c40088031fe60c54946800115b11b4e106821316ae010456c41c3a1be081c111800116ae1cd47f9876921960f840e18ba509ce0aa42f186d2a22b015c21c91d3004e013c0268b571652086409791150e6a1d1c3b481c3056a2e9436e912517514a36021803f17121e9c59451d38b9617345c4804f16ad472e0e882689a8f06240c585bf1a8d400623f83f6975b083c0444a0b894a2c5a4edc09f10eb19cc5d6409f86d20d5c137809f173a2bf443a89db1711280e304862c93b7010c56c8b9513b6104421184391405276e0218ad9009a2ca45ca804f16ae096c01385630ad2472c1038219042a082c8008b9917062d9486f8dd30c122ea42978b3b0406144450581470666276a8e5d1d3038140060218ad9009e2d5c026855b0ad20fb428189810432082c5cc8b650c12430243acafd173a027c013856d0ab615a41eb85d108de124c43a825b16ae01040258ad916522e54280842f239613b43d98aa50e7602fc0008085040e016c02c8057171a2d9459d9001080605ac1014a03a51a2e6243ac55b0ada0f5c2498afd173a11bc04f835706d209bc501804b16520f5c2ad856910ea2e52501c55b0ada0f5c2498afd173a11bc04f802706ae0da41378a0300a2060456c8b5708de17445c182150382260c3b682410f620f7c2088419251b1c845c64a0396ae00fc5948a03055e06145c14a0386ae0d944eb818505a921d628084ed140521a64348be7086a2faa434c41f08462ff204fc09f251a0d5c1b4826f0ada06241af855b03162e7457e8ba116ae21d412d8493079e00940db828b16ca21a413b8105162d4a361ab836904de15b40c4855b03162e7457e809f16ae096c43a849109260f3c01281b70b6e2d949468207251e07045c687670c02019408181e904ea041407a8b16a51b06dc5b28851041a19bc5cc487596ae096c0c4818b10ea11b42378b9117120f3c01281b70b5e2d941fb844b08922b6411d820b10a1027e57e8b9d06ae0da4137856d0312156c0c581b5206e4a4c01284931712081c1e8846f0ba200d45c68877017e210494b88cf07be027c3d98ad90e764a3294bc41708322e641198ad8a52706240c59292a52b027c3158454a52707740da85ad00494a461c683b090eb06240c5887510ee0092947d027088210fc11d528d80b6021a434c189031621a44338024a51707d411f52898c2a01e48e152878192064a942c1ef25070ce411f528182aa0cfc0c3527f8c8619242e1527d87aa0f4429642ef87120bbc1d8927b8f1a1e7a93cc6f70c6e15ba93bc1b9036e0a221f4c4c507d2116a93ac6ef0aee1e52939c4db0a010b4e1698290a4e30944147526fa3d2411c2c9526d88b6114c3039002a4d715dc92b52698aee495c7f78592a4cf12dc932c57724ae498e7f785948e871d0c3fc52618c42497e2018450a4bb15942af852ea4b7067c92cc75d0b25495e1be80bf032549567968c9508323d22929c1ef051949463198464a0ff41fc0f542918bd60782146c29106ba0a32927c4d70f994936387924b8cbe490a91bc6c7246d28ee1948323147549263548ee4a48f07bc922d13b0515490e1d3870a83430a5c07681a0a4831a7c558523f8c2607fa91ec4e3027548ee2aa852ea47301c40fe523782d60c4291ac39b0dfd48ce2c59052857b0de40df832b0579097605b825ca463179c0ee47978dde1adc14b87970df9406e072901a84fb48bc13e41db8bce076a917c7650f0548b60fc8d48a4571aa47c752298c9619142e15227871e1bf2065c0d10195489612583a7051d032e0658024a447157c24852218bca0fe290fc6b102b60c4a90ec5650921486e0f182f083430e4c0af86b903420bcc90cc78d0ec1485e2f483f6a42b183c0ff52138cbe0e9c1458071051d484640d86fea41f137c09d520d8416396a3e9c75b0fa5204e3978812a4171ad437e520984d2481e2f381dea40b071c16b520389b614b2900c1e505e147fe0388024a3fb1e043c751fb8c9a0354137482385961aa2254c82309513e961cd8fa50df947e63088406a3ef195437f47c78dfe1f1c25451f586c609aa8f9c4db09fd47c61ae826aa3df0e7c14751ed87fe14728f5c6bb0df947a61ca91e78d6e1bf20cac1470329479630481fe8fb31f6441251e38c2244ca8f0c5eb03b5477e232856ea3bb140c27f804d1019476e02581d8a3b3056c358831098b307bc1444c438e56129a3a0c5e103b5044e03b84088187030c075819f02261d043b14293874644a41494c41a3b2310c03280631881310e8ec8c5900c2310a8ecc05700b2016c6e547b580b2108c30080890f6a10028ebc5e123ab01040ee4135826a0a9a8b7c07122dd474e3b683150003000404440ff8152046407f51d180e644ba3d5c02f0f56432a862c02b222a41ec86251cf8cde114a2eac4f10ba947362e4861ea2db01c48b651cb805610bc8c451c98f360eca8e3c4370c3d46d62f691b4a38b1a3c15351c38bda013c8c151c184023ef410142fd80ea0bf410151bf809617ac16981dea37b01241fa51bb8a4e400a8dcc5ed009e0fea23bc0ad08ed46de3ce83b0a23300b404451118052015488c400584464442000c005000146d602783f88ed71dac0e151b38232422a239c5cb08e543f62ef84490f851f9e02690fc8f8701243f3447387c20f7c2bc84d708e61f0c3e75185844e46128d0c5df2341) (ReplayFast.packedGroup 6 0x36440e8fed09052b5e56b8086962b2e7457ec7351fe6120a56bc1890316014c02c8025162a046441647e388e60f445f987b1102a1fac0c580e1211e095c0838ad70fc61db418a808700b2015408c8b1495af2e740c580e104ce2d5a3d8c8150f622e72239c8150fd62e740c58b8d00b617d423987b1010e1cd418a8ff30ed2200c40e848301c2474c30f448388ce120c2448b9120ce2e2240ec7eb173a095c13387e316ad1ec60c58afc88e7016c5ce818b020e11cc013802f01b612245c44473820e1fac5ce818b08e6036c89280d908ce12245c8825704ce2e248338b570f661c943f14473820e17d456b80b70fd6012402391d317122d5c40e80df04ae1f8c3b3876d20da1ec420083df08ba12c4239481d80922e242fa87eb173a120c5c8916b10392bf6013802f005a2e245ab848904ce038240ac00116d201c45b28b69102a2bf4000806f0fd62e3459d87b517292da640a8b6917192bf60148afc96d32c5c5b48b9c924f1b1c29a4815902a000403c8b7100e600343f58b9d0cd62dd44938b6496eb10f486549279742249c000805301722dd43bb8315010e2e0e9508b9896eb17ec0f48277162d2dc6000807300f2014c3f58b9d102a19ac5b68ba117122d9458b8b9915fa10c48d14b6d887a2cfa40ac00100e601e403b801b0fd62e745b28b1717322bf459d8b910bee00a421b91a522222e8439a8733062a18c43068ff30206200c40a90bd17122ea43f291cd17492cfe23f902c8fd72e7410388750fd64a7459f88eb000201e443a87eb253a081c59f88eb000201c45c68b1716d3129424d8ba10cd62e4259fcb9904322d5a3f5c7eb15b12cae5cc821b17052c96202852c96032d941078b8291d7011c4754aad96ca2d5c1058ad892a72fbc60048eb8bce099c0ee47eb82f205fc3f5929e91d3181487947eba546061410385630ad22ab43f5844d088e14b44748b8d167615a42ad8501172a062c0c4806b036e009428788eb165213b45c448e98ac615a4296818506be0d941868b3b11d20b945ca8b8d0a1e024c0c4818b114e22a401248e98ad2156c280818903162c945ba8b7111d22db23f5c207030a4a8c5568b1d2286028c033806d16ca2cec2b185690a5a06141b2835f061a0da41728289172a2e3458b850f0fd6254a556cb01155a450c035812300012ab65b48aad163b048c047800096032ef45958b3f0312158c2ad8569031611342238501176214b45da88e989da143c47588e901260092556cb3f00c206bc5de8b2b0ac615a4051806700da2c742968bb50a1e180455690010bfa2ee4580841b22f52ab65de8b2b0ab615a42808bb109da1054556529fa53e4a8e006803d00014a7e5cc8185040e4a7c5b2821117054a7e0c4818b036e01ac896802500020f4409191252527114405151258906423a5f7d12517dd25160c4818b25251dae32680d88baf175c15a876a925324a40648944a2630da41ab818b01b6037c023826aa24f0494607c03d01452fce0c4818b036e01e40124b7b8a5e400a5a7c2c70a0502162088084969744c41ef4b0f8b8e084c30f49a980e20412434c9a910d20da41af800100e20a2c89389a910d20004038807300ce2b64037929f17222c3c0148b4f17e62d2c5bd87b5181d4a7e43a929c969f2e4424c8b8c8d77057c35d8b4ea5370ddc94b49a99352000400688690cea4a7c0d484cd0992061494d529f9352000400688690cea04a426584cf25372b644068b9906d20d7c1478b1725424a7c94d919f25394a86218843917a54a7e07a898aa5372e842528b8ca33f01e48cf49a990d22c5c5c8849d174121a643486690cd6158c2ad85a103520004047812a90d302e400086670cd6019c039807115b24a7422c886913524a6c48c529d96ca084c5cc529b8cce19ac18c8001011e2b64095807301f21164434898b25330ddc1c69297a0ba3ed67d38fb4a24f048408047fd8ffa05223dac50f0f69287630090b8817300041b4856306be15a457e80b9162e042456c806900d601b459d8289171a2e54296850f030a1fae5b28b3b06be0d945c1830d05ca03ac50e40b980a6019c039807100de2b645c68b65167600a40d78601172a108c3f58b8301720604893812f16514a3e94b928f082e10b45f5529797962f5c2108bd2a51f4a3c5f752938b5a16bc01250018bca010c2259000a51f1054604528d883a10a45e5512d8312062c1e78043004944962098bd6921f246c064890e961f2c3c5825115867e08da587c499161d2bee0b5818693b705cc1884927805a00a457d42d380960b4a468c0c9124d20a62dc86508da7016c20041c38c624202000c9db17322e5400086e91705027e1e783d108ad000600089db1732027c5ca81c3224a05ec59d8189031606140c08ad91652015c09786d3004a0f3c1e88b8d08ae143c46846d395fa2b640148b9906d20d5c0da81ab036e09a45ab8b650476083424a885110521b4a000cafd13b62e6404f8b95038644940bd8b3b06d206241ab8563031649f401281b5035606dc1348b5716ca00cc1068061030a060456c823b165200044288829025e1b4e39a80bb0e31070e5ca89db17322bf404f86d316ca070c36e8ba88387474c013912d15b210e40e18b89222a05ec59d5125882210b42198b891722432e2f290008da71b4c21c842d15b2010c5c446d38da617dc8e98afd0c3e))) (q (q (ReplayFast.packedGroup 6 0x2f9c1b791d704860c4413c815b03314d1e0e38383053605fc16a4ffd95023ff49a2cad526871adc0768fa49ffb2a041c99343267e3ff29a1c1c7267e2a7c1c183c506b60d741cf82d51f8a28d409e80b725421d7c0aa8fc7159615ec0c753419f8e063a99fc3ab20454cf67d19234a24f192c893533ba47e3ffc0fe80750a61314e629820d19514ce61d1824b0706071c19881ef04d63f8c3338238a66f160c7d85311a6222a0299ac6c70e194cce3588fec8e4f1c9c3ce533199b6042469e51e7876a1e6c40d838f23cd4cbe32191a8a65b055416d532b97de2b2a138c38304e20b52994c1c704d94c3e191930e8cc7198c76153278c9a09b2992c13d02aa06442bd8acaa6470404698532181d634f298fc37707164c769698b74a6374b2c3cd53198de62b52823c377208d4c5e05084d2a62b054416a53138c9a09aa988c9c903ca28d2987c3b10f36206c8f4530d82e2061a985c38d23fd4c260bc9284a60f404c29853058a1214c2981c169080a14c2980c79b25ff3e9c8ff52fda16a3fb28eccfed23b2067297dc5550aca124a97cc32d07694bde0dd92b6a5eb092c1d3865f069e4abc3098fe2a03748d480d819ea5e711bc77452238aa6488a978c35b05a94bbe326909097cf1bdc127836e8f4b2f9c3d252ed80ce028a975c38306de0b540e890889f973f2c3b152e9896a0ffc25352e782be4b961d6877f9f5206721a6c7890efe0794190834ca5c7071c11c52e183120a747dc41998f061d940cc52df83a2054416d52399a6248e472952dd81d60e5c0cf49a3865a268a1a6d201069a09e296dc4c522e14b660508458a5af01d410052d58d4a0b624d1c32313454b4e7e483b2a3a718ac8e951c99f4e4722968c3e5091d4b3e16d90bd0a094b361c18363058209a2965cfa720b94b260758faca58f0d8c1aa836922bd4b161b1835505ad4b0e0e792c18142090295fc14b00494af614f92bb85ae0b6402581dca5730e241d9487f90fa21fc2e152b7853a009295ac3831f723f6414f85c2a567160c1f2917d09fd09f682e839704f94ac67d3819ea3af1b148eb52af85164a9c14752ad874e1bcc36286bf22bf3f648af836ea55701cc22b52a980e2437a953c071040549f693e85c2a13f071c11d5063a0c6427c7e252a5853e0dba951c3cf07a21142950c0eb033d4a7e0af8198a51f35946b486e31ad54a361b78fd9049e170a943c1d304d948de02483fa8d231a442e1520587ca122a8ffc0ed033d47ae0e8826c857f0afc1b751cd8c5647328ebc6bf0b85474e0f791cd814208fa8e1c24f235146b632f862b0cfd468e1c6819e8cc319848d44b99838e2e6416a5189849e18ea8b5c62b22d5461e0af819ca2fb1594245517b87ca1412138c36304e145ae050914d838e0902893c38303a6092c13550498cb219742e140c3872e030a5dac6ef20912eb61cf8bb485ef105c17b4b15844a2c52587c5f7161d282e02c8bac92a7282c4a95125874a48da888c3832409125621c8494a02f018c8c340338066405a378c03923111a2637886888f270f343c944d9879a1362829c37d20a543ce1ca91ea967701b459d50d7807646b2865c42f21ad175601c85d4a18b18348dd4f1d9e3a1b5c36f86dd1e1d2dc62f38b7097e70f445f950bd809e45f2856c23323ad41e6226914c881b01e42065069809e42b2833c39b1f4e206c7f6819d0d62056c29750538afa4a1a823c57d07623f249435001a05a17f41344fed87361bf27e8c1ef1a913efe2c483a50e113e362c084c90b4131661ba83ac97df15ec92b4be79f4e206c0ce82e90df92dd62be8b7497971c448294b098aee164a583cb09160e15ba28dc51b03392ee61ae835104d51ff605380310ff92ed67e883c49763164c5d2d0470df92e8629b8fbe973b0e8c62c4b9986c60d4c0e3826a972b0a2c14780a923fd2e361c191f505ad2e261ae8351170719341374b758182064a1a7c3a70cbe1c1a171c389048a0eb41a782e304f12dc6023826703c12da623c84850add2d962f181c285ef00bc2e585f501121cd43998ff320da0f8429c86d285eb0bdc1a482f496a740640cd4b3b888a449a594c5e704ca077258ec03b0bb20f8258ac06b0c26470a57ecc3b1a72084c69249659a4234941058c3a80ab06240c5805490eb003481341e9a0f207a2239c06f0209014e029847315b120561a082368fd71fac5f58be7084e2f2a3f5c7eb17a6106c5e747eb882a104c5fe4473963a4a8c5ce87eb08222054000908f10ea1224239481581261fae5ce85630ad21fac00080b900da01a4296881517322e3459d8b9515fa143c4b24afda51e40045c8841d08662faa40ac7eb00022e74333806d10291fae95187eb17392b5e0bc852e94174a345f38417179d21d60c5826701b111ce5ab8b89007611ca40ec03b0bb241a240acb8d1742019c50547eb831603643f1c64d01b51ec603880fa890700747c644738fd62e740c580db01b2119c12b826716ae17641ef8fed20d1014e5ce8875173a205402984110bfa2e0a029c053173101560da80470049014e40a8053001a012402287eb17122ca48d98b1700aa43145ca40538f6211cc1e888150fd62e745f987e3090620740298afd010d014e0c4818b00a6016401281b516a5207640a87b10fc6120c23983d117e601f43f581bd04762c54043805515ad120e5ce818b020e) (ReplayFast.packedGroup 6 0x49ee1bb8fba85e30a5c1c493af24f60bc293bc021003649daa1ac1cb04d950ce2f486aaa863072c11c542d86f650b2a17c5e90d4950b615d93d4a7e70e049f9542ba14a140aa14c69f15951a3e34786a6a84f1b1c8645425871a4c041d854238d2a138c153542185460c3aa0fc297057150760f783a31fc54e861c793a089cb139434b42ef852e0bbaa0dcc7119b6043c7625419830a08ea177c31b05dd505e37a82a506dd505600f801101b5504e7d3881b203550461b99400a81f0ddc1d9531d86ee4c727e1c29706363f0aa06c6b10a61502e7e393d4a813072404b8240a80f06d40db82388577051c15d54058392035c1365403807a036aa00c38f27ff0ca41d847978d6e1e5a9fec0a1030d4fee1aa9344a43713143158684852308e4148823e9043056c35886531fb51e5e1ca831f052e3fb47d2879710420394121878d24360a229fcc3c319994fde34586cca7eb0e7c9f9c34107894fc61a0900ca66b0e9499a469b8d361a742d253ef8c0e170a9f6c3a303de0cd49f68765104a3fb491a86b10ca649129f6c33507364eec0ce80e502b64fa69f48b9ca7d70a2c19c93e986c63f42984d3091fa14f4e34993d2a7cf0a847e853e5871631629f1c0e517390a4602082908e471ac490d4143827e050c391470185e21c040f1865317594f860fc8288a7bf09ac02393dd8bc2077a9edcfa7103647641b1901aa7b3178413652d1898a4b429ebd3a30aca41829eac37b0af6051c0c8501b8736406a8c3c393230d48662d386a6a303013c8c042f382be0bcc90c819ca7a700441534fc3875a3f0c15c53d18bba1a9a3abc39f07890aee3ab82baa79f09bc13593cd808e466a9e5c047008a0b52568c6b70d722b429e4d3830f354f1e66f8c750212350a9e2d08b00e6019c22a53c385b2012c16b53c18046005406c5315839a4c529dfc39b03394ef60bf93b4a7770e6c0cf53b987e2055c80253b78b06124c2b28506a76b4c9402082d4a1af104486b53b3880611629d8c49d0dfd4ebe1c483aca75b17842ee82da8333408c19e8198a7570a2c14682511f5d4ea632980e505194e9e2dc85b10da14e9626d93a387ca40120ebc1d705b54e867d986fea73f06e40db828aa73b094407e53618b161c3274cce991c3a096c6665345851e0a2c038908aa6570864631527781fa49da992c2d5271607728d4c067211543660f9828c8333041c0cc81a898bb1bdc86c419986fe0664329900d267a2b520ccc199268a0df44838903053631741cf837f201a2b549b091d903f61d4c829932b264a2b1416c938b0d42170c93f91a8a67b0e6c99e51a984a646a29cdc4db0b060f9427f534586fe40349a25399895619fa9cbd35100ea0a229cac39323fd4a9637a92a4a6a30a3c144860f040540d62c1903498774d4461d8109021a33429c9c68b1fbe1a9262ecc5d067a408a3ecc7d90a2d4e46271856ea71f1cb49c6c375076547661cd8fa7103647629c5c2d50bd60b629c4c6530d054e1e16b85e725754e160758fa4a707206c7f6538183c60c3a9bfc62b047d47de1cc91f698bb3174811537d8c221b329bdd2cb0ea54de61cd91fea6ef184c36653758e8a052262ec37f146a40341cb80ed268a0e740cc824515aa4d8495081e318b94d169a28a8083330664508537382e60b52917c2171cb540361d0900c98bb48bc13c4c579fba14c2622cc57188a085c62e532f8cae4cba9b8c5530a014dbe2b385590a014db60878c3c995b02fc65653638d72135c28d520da6c6389c9068c6ca6c74d8c10982191c1d4dae37584ef0dd94da6033806b0511059e0b3922ca6cf0d8c161826aa3e347c41e2536598e2397c1058e30a6c7311c1068c54a6c30e6c14d830f26b24bf6358815b25f9063e060818ea6bf1ad47d2534d83ca4d3285ac39b216a48d29aec5690ac614b29adc417191544461cd9110a6b30a6c186535788ae134a998d33118e11f8e3f18268a6ab05e411b4c3b987632b40878d3496572cac56c535395b62e1c10d8b9aa6a330ec615810b18d14d3e35282d6a69b03ac6924b1782b62c5a9a5cd311a320b9469253498d6e3e92630c1e5064a394a629cc5318c14cfe30286cca633019c051800f01f54bae1cd90f302be42d2893c2c106dd2c5e09e81868f6300f41344199a67e2a7c19e890712064cfc54f838303320a6c1ce92eb0f6207e40fd8b170dea1bdc89385c2962f041c7de92e10316014c05c80250c7a035c89847b1873a28d407587b11f4a1ac435a831102d62b3a3d8c107146a03ac3d8839703c64c641b7824304f21e0c3b292dc8f63062c3d88b16a5d70e0c99f8a9f03320e741e2829b061e4d249758a34a6931ac41258fe305121c0c0728fa515a94bae0cc829b267e2a7c1ce830f0d620c34483838301d63e9498c817302c6059c16a92eb00aa02e2975c38306de4bac0a89088a67b48d4412876523fd444612582891fc60394329933d033d066699f8a9f03324444540934507064d1e1cf900ca6734abc91cc6090515444654089c9146a4c4407583252471418e90a923f0e0d3ff6035916097cf0a3c144860f13b701ac101419983322b540e383831ffa0a6c16a933f153e0e7499c8a3501d63e9435889da83333ff40e39347046e07bc7fe829b2222071c99f8a9f020e241c1ce83830de64d1c12085dd046e07d40f18903146a0e5c0759063162e)) (q (ReplayFast.packedGroup 6 0xb9445a88a90d6a2bd45fb8be1182a54ee01787b4a4fb49f45758bed08322f5293ed27d15c2108c5e6527d882a10bc57146d58dee1bd42b086f30c0a49f436a5539977e10845db4bc78dba1ba45e35537aa6e105c2108bd4aa6f2fb42168bccaa6b1b7c36e8bbe845f08bc1198b9b2a672e1c3748b96aa63182c33245cf8dee1bd40da83cf0bda170a1eec5cf09d611a41ee552f8b9617245ef552da36a130c8dc4b4b88d217445a584c0aa5701ac0208225014554a626884c901be19c466d55278bd23ec20f4c5f703d15496265864d0d01548e1c6905887c717641f153cd85924f32a8cc5532405545ea8b9519192154861b2835f0619547ea8f95211eb2107c7b75521884610d47a8551f9942326c20d8c90aa1f543c7a88f29084e3d626dec2af056236f2a8ec2b12a3713bc4cb55199e5210bc7ac5517aa2e328420c8f38aa2f10542118c88aa1f543c79c84131edd543e1fe841b2a1d54561048e5eaa270b8408190d4a10b180484255119dfe105477a550f9e6210547a847718ee207b2a86ce231e0e542e15a8d90aa134b4c7d054c38a6e2c2273ad4c3244d39b673a84151cd9541e2b2855709fd54162a984feaa07161c90155018aba1682607d4d9181d203e2c184fe87c7203c1f151f1870247c2a7fcfef0b2153f69a087ee9f6315fc7d854fb8d6a3db2a7cc607080d53de1b983291f6553d61cd920aa7ff0dcc9ff54f381ea12a2a78c53d0b25539e1bd8190a99b533421884251d45063e2be818ea3a70ce48e942f780b60bda9f3c37729cd4a7e1c9929ea73f0ce49f3466184a61982272c2a509c9431603b90c48f070da4029863d06ae09ba171c78305c52e569cf8b94a9c30ddca7054178312505a908d2110b2552b6a56948329df320c2148c9ca9db0b5c3f382d49d9734dc7658e58a9d70df40c954e986a20c42a73c37d13ed15062a08ab70a6e2ac22a0c53b0a822b22a72c017001a0382a71c9f924de278aa70d1210325463e0a5918e9caf31a41058e56a9bf17a41fd54dda90a18b2a6dc7ef0b29536600b800d01b1535e6268594a9ab18542e154d387362ed291bc489246d5346808852aa99f095431d54cd9d52106475854cb9d8e31ac10d8e94936f532c4da8537136d532e2a0853b138152be64194af193953266368c65082e319aa63c5650aae140aa62c37d0321530ea398824974b2e942ca5211a4221fb2a60c35b06a20b5aa58c1b529610afe90682bf17362b6ca5fc21316cd52f61b1829b255d52ee7ff823ea3eb036c0e891f52795454e26f9152a973137c0b8508d853e4232a5bc4311e554b7e1c181d125be4d9c16a54b5816e52ce1bb8192a95b52b479984191ea552c60dc826aa95f105c64654ad884a10c479154ab8bce1942a54d1b5091d529e31e8052a31f138c8c754a5a3d22852a51c16b26b1528625f84bd0a862a92a4fd4810cfd5276634820f1cad526e311900ea93317742f082d6a92f177c1fc54959f524e32788cde51e220bb4733536787064d9aa49ce251cb2082c63548298b5620a2a42c1b5290952462a38ab681a7034c0125153853a454aa47c5af0b7a1942a46c5e723a9463e14e918ea4b349640cd5477858e51daa45c6a305ad4236350908ca91315d44b7528d87064a32a43c4e10d7a14ba979d2f31e0929ae1928a6aa90b06dc11b54839e8e3d942128c92a90317941f952378bca48da95fc03f257d51fe1d286bf28413846898800098f301b402080a2989b1d740ce4c49a4b20672162c38d1f550afe16282be988b313463c8c49041a08646224c79989a086c1088c44989331241098e10989b313463c8209042a311263cce69041631e2626ce371c2e083c626547da8fa51fc106821918b551fe62582131c2951f67228c9d041639fa72dd47d1ca6396c10d8c54a8fb51f4636821118c551f6109820f1d2d51ee14e814b027551e6037807126b151de81682c90a0951d62ba8a90a56f3f6495b836e8877187421d52e3867e4b8aa39c7990b29258e2a1854712c53b2e13b8ecaa8e316cc2d386a4a69f06d40dd934ea8df01bc0338186a22b071c88a534f8b8216bc9a7546d9d92334c12d8e24a8d70e34a34c5950eba067a7dacfb5033d519e1cb925aa8cb39641728dd8a4030e4490054638aea15cc55f5461871a496aa2fc2d90d164b569c592d4a8bb186433f45bf8b7e16d4368501b90363e9c12583a32035516e00c800d02b13f267e4938c9f670e3c7d9920a84f7091413d50b180ea14b20edd0bd03b642c4247542d8d3e50b2a25c32728950be61b782f9051150a62f586a6a08b50a45314d65a08a438a6a5cd651a961b9c6b54d699aca35a43748d4aa8b3179c0f05457a0d207842f3848aa8ab06149065453801e003407e545183be00642d582a6a89f162c38546919f821a442b7544d854e0dbaa25c1bf1c39362e15882af1b15512619b83c4a88f0cfc0e68097046d511634982a685e70e4c179419586f60652a21c1bf135906562bd8194a7cf058c9f3544182f643223bac77503d950fe1098e5ea7b70dec3cb511da23a439a950c39925414ede1d193daa3b747840ed90b120d2476c9db543d9966330c15a8cd6a87709dc72f543989c215ba837c61120dd50de12283790e394ebe2d990cca7030de43cb482181ca208297ec3a303de0e6c7e892fd061d0a563af87630e3a1e0414a938104f1) (ReplayFast.packedGroup 6 0x159c30a850900f2001417f8b7a964f2bdc59349c1888a04a463c49b5973e19dc5d742f782fa2fa4a6a8c0305ee05f45f494d518060f4404686f70ad61bd41b685610ab206d42f591bf20de2e0460386df1775175637b94aa85ef30143718bfe82fb17544cb817d0cda2eba0becb9b132e0bdc0be818389362c6a0bec08d22da2bfc5b38047030605f41fe808d04262b6c033811725250bde4cb8b8b030605f44da8685093604b404686f5173e2e6c58d85d105ee45b43d48b6720da084c108908515b62e1c285904f223641da4dac9970cd22eba4cbc499174522a62358afe8307060c5c546f18de6306c8a08eda830705f40c18b928bab05f45c942f7806a2eca0c1c18308d211ac04682c795fe23ac5cf4183811a05f457a89be82fb2d042ea9541172e159c2ac84ff0baa0b1c45483fd025a023417b86f1132e26d422b81830dc617d459b87a70f5241b4889817d1699265e27584ed15e6060c59b46f1a2ba17561638b9711520ff4096808d0ac215642b38bd9168213fc61084eb136a115c5bc85d502ea14b45a4850f138117565e08c2106b20d9c59982d90566265a163c8a916fe2f645cb83fd0de2115c09685590ace2d0427f8c2124821b9c27586d914a22f0461182c70baa2cca5bfc6f1172e0ff437a85610de6159c37186dd16822bcc61482130fea2dfa5e6c5eb237e2e06164936f0d591bc63788b418bd62d02378cb97115215642b384ff0de22f646108b790dce2f025bcc4eb07fa15842b3817d0a5a2d242878ac88de32e5c09685f52a5e2f845ef86f122262d340be915c8de304b43db8ff30de22cdc0c186e9178917565ec8b8316f2019430085590de6159c09e84f10baa141c3d4810320da2e04842860b0a16307436782e103da19545664b838dea1bcc30982ff0d992e0637a86f30d961b3428582ff210a2de25bbc30f041e41aa5a7c04b23612d0604686f5237e4dbc35248a98cf22eba096c411025a2d3c454902d24f92bd6046856b0ab21234475848a95cf2b9c5718be9086a2fb2454caf5168222a487e8b7695cf2e04573841b15d52e0620f842317fd22a657a808d168223ac5a7812d0ad61564245867911512d06046856b0ab22d0485e848d0cea124a5a0c36b06b22e0a57acb41169e04b45778bf108462bd25a0cb4f025a2e042128b4097032e045714b4f825a02340208b4f27ba46045e6953717e12f36096808d169e460402093dd182a105c5e64c15aa6e2f625bbcb771726106c5cb4b77825a2e3a5a7c12d169e2e3a5b6c0ed12292d3e5b6836100d201ac0468367182a10845a78319061a2ddc5a382e5042226925a7c12d082215642b395372a7246d48278b4e982b2db40338c151736180c5d184a5163530565b6801d0dee1bd40da85cf0b8617845ec8bcd882a302a5b6c08d0082104405181290822023402080a3025a0dac1ac8ae1217a47ec8164ae195c22db45f6841317fd2db6213841517d12b865e68bd108362f52096c411025a2b84046804100da31e41e8836b0ad606d45b68b3b023e02d40128c15231e431a60ac08d06d60d640ec81df0bce09ba5b6ca3b17262d0e2198b96825b04b451dd4d5173504b6096843917aa2d0c36b95351476304a5a1c56107a206d42ac86f70ad60db42f68b21a0de3052570c12d15c217b40468411217a5354577836b06b2471c5738b6d0ffb1f0c137412d825a10b45cb412da9aa10445a18aef00da465404694d516862bbc208806d008231e41e881b515ee077c5bc812d1806109c605412d835e0aa41e3836b0ad6047c0928b21161a02d402f8025257e04b459987fd09da302aa6ac1b50bc24fba117c67117f502361178b8f011a088c11381b515ee17ac5cd915daa7a2e1a5a8c02f22b92bde37b86f507a2535239ac67115ed08be1178adb011a089c5cd808d0e6a173c3098b5121bb1ba436f8c1496a302341118b868e6b55145c58ba700b6081c37a85eb16a21cd47f986a509ce4372aa2cb8b040e023411182f70dca2efa9bec6f50de64df2aa1cae7238f10cc57545c98b92471aaa0cbdf0dc62f5286ec5cb086243722e4c5c9174d471e8e38b9294d32f845d34a3b8dea29a2046ca3b011a43b637a8be114d22e9a5f0c6e3172d2dbe399906d21da4212534c2c9285128ee0468231173522d619f9068811b0234117823e811b188c04646d5947629a418f8a448da7167c5ff408d836a17849f79541170e1b5411786f70dea173c2e186d3179a00bc93e82070dea1bcc5b78b7317ee02343bb831514151b4e369841917c22eac1b38361061e081c37988b50dc22dda45ac2e7116a1ad440c4be18dea1bcc5b7c6cb02d61b3240cc81921091b4e10386f50de62dbc300954317c21b2c366850b05c249f486a88170da5550e5b78207011a1ddc3dd90e517a955061178adaa7df1bdc37a83d127dd54fe1e8906eaa7b1ba43728c1295f300a40158af8aa7700a40878086a2471b8c5df4bb388de0f7a5c0c42115d52d462189122968710bc6054b4188722fb257acc0b084a2baa36ac22f047e188c36a48a997f62f9420c8af68dab06d41b38361061a08bc11f85e10daa1bdc37a85cf0b860f441b38361061a081c4548add16d62d045df8bb72a762eca454c5610ace0f4429a8af516722dcc5bb8b810a1a0ba44544af587a249f42b085670a6a2bd45a88b4701162d0a57ac3d10de6)))) (q (q (q (ReplayFast.packedGroup 6 0x28a24ac3cf07a21b4ca6684950cf2545a369c495147619e4369873494770f3c1e895169417162c2b746d387a20f3c3698801882a108464247eb82420a322f8c37f2019125624a85f087c700ec1f1473587a20f3ca5746d398fe10b464745f187a20f3c2f88c83191a104c64945f187a20f3c40083d1079e3cac20c8f468b930e4ca6b45978b920f441e785f10b2e1fac255859f0e6a10545fc45f18b920f441e78ae10956167c369841517f5165e1e883d3079e0f542f8950f0b36165c2b745c987a20f4c1e783d50b9212aca87859d0b322b843f5856e91d70f447564495892a0f441e788ea93830b8436649b587a23aba4d9c43126b523ae4548c7f08363202454c427082a322a400c42b083e3c8a24ac42f09291ff619994a28b9f133c2e744e989d21f3239acbfd0b3e305a369c6d318311bc61e883cf25291726378859f0b361722378c3cf1e622f445e785f08c2f0e3c1d845f18b3216747e045d589560f441e78453096e12bc04e88408b9f0f3c1e8809d08a517261e78be317ca165c7e0449587a20f3c21a84231e410bee76785151bb10bde33a826c85930bec89442c78b9a187a15fd1cf0c5908be26d93712405060ea6694c8825b178c853408d8a02485c281408b9d7a085c74940878c221f92014c04f000a2fcc94440058052021c5ff80050b9e02348c0812d17760b2460286e30db2022a096c6e10dd2022e60386051805021e04680050bda42f41b58359010e2cfc3fe4087800a021c045808d23020b248df85cf025a112c224843d03060014224808b0dd22e6a0c1c6f3165a2f0456e8bb7178e184c5b58495042622a2045c08d000a42f4045808d010e46fc598800523020b245df85cf0be204b4816844b089210f45758c0b17da00ac10d805b01120c54401861f0b8e303433b8c1881170dac1ac848108fe09ba043c08d000a17b42ac8567010e2d3c281808a810f0014043808ba36a13148dc4087811a00148c0835906ce46aa014c0292a66021a014c08b005200142f6808d0ab2159c827822e811700142f6808b0dee0f3c37a9081174600142f6802920e20bda0becb8f175614345cb408b800a17b4014907107ba2e5c00285ed005241c42e7860b010e04b40be904f171e2e1c5b3808b175505f63718ba6810f00a40028087089a2e6a043ca3b030600142e7808d230242f481691b5010e05541ac856106ce159c16c8b9b0c0a14ac32686f117861b846064087800a46d48168029011a17b42b3904f057d00a6014861700522e3c0da80050bda2bdc5b380050b9e02348c08adb036a17b457b861902fa23ac2b083cf0ab21bdc2b5836d20de0b1c1648183095617c409680590baa021c18a88030b910b1e01482c70c2f28ec5c742c780522e3c00285ed079e1bdc2b5836d0ac215640da906f21ba2e1a014c3fd095600142e785ed079e1bdc37a80290c12420422c808d000a42f42559171205900a600285cf00522e6c301899680531cd456d861907fa00142e78617030602348c0812d0de6016c0be8801115223ac0438029058d23ae0c1808d021e0b1a454c7332a262dba400c49916f91cd600285cf0c162eac36f90ed170d175630c80050bda023401585d511d63b6c59a86df169e2f0a2eac0050bda02340148af9169e1cd20c1c5d515b6023400290bd0c7a0dac1ac826f11522e3c0468005217a18f41b5835904de20040c148a9811a001485e844118f20354816480180ce045c84547498a5a1b3a045c2110115175631e85d48e6b2c3458986df1605175625580050b9e1754a6a860d0cfd175600285cf0baa0234002807d0956173c8c0812d08b219fc307817d1371175630183dd97460bde24c8b8e857f2d3c883422f969e140a0bec07d06d60db41b082bf26a500165a6822f29aa05f403e80050956116c809422f97160014117812d02fa2d34a6a8b9b16a23fcc4008b78845f2e7c1178005011a23ac4548b8a845f05f403e8b4d29aa0014255845b000a12ac57a812d011a26cc5a694d502fa06d45cd8b9f0426179c57b8b6682fb05f411794d5171d08be5a6822f17360f4400284ab15ea1bd40da8b4105ee1b8c36e8c2518521754308922885ef0f4437b856b06da15842ac81b5181a304c2f386d7164108be1e88005025a1bdc37a81b5045e0bdc39a8bd9183a18342e185eb1842302c1ee87af0e9205e40bf818516922ccc5e082b322091cd61e886f70dea06d45d1860d0b8617ac53442f7845e0f4437b86f5036a2bbc578860d0b8617ac57986e315d508be00286530c7a4e62002c005169907a65db836106ce18143048bf716ee2dca002d4d517360bdc505800517ba19c45f2400594160bdc002817d03d2270439a8af0800b282c17b800502fa07a61178bf4800b282c17b89b50b8e2c3c5bd8005184e1b8c60840058dee1bcc306866504ea0014a5f812d16ce01640f44b0f87a2282c17b86f70dea06d458785f10b8617ac8ae4b0f8c3201f49a989b50b8e04b47f483d10dee1bd40da8ba3172e183486585c30bd62e9a505c2f7136a171c30c812d0be62cdc5a690ed17162b6c5c39353005e2c3c30f8ff310060c545cb86e30f4e282c5d3808d036a17ac8df8b26961f17cc2e3812d036a200430f8b0f04362dac57b85eb22462f125bdc08d0dea2f325bccb0f16cd2d360be8b8e966f05f45c789c1811a2702002c08d0ac2) (ReplayFast.packedGroup 6 0x2ebc5c789938cda19e44cb8b92932318143654927824e037a486c6f50de64cfa483c9910646264a47ec5a70d9523d625b859491df0e341bb857725a6064a473c01504de09ac054901e91cb00541d1824b05363ef4970818b0f064f2c012947927c1236e1d0936091af0d8c1aa82d481a7005406680d2919f00542f381c29123005402a800091072ad429c8aae90ef21dc4418cf908d233b2441c46d08de3caa43bcf6719fe11ac79a48578aee0e3c1bb9056802b0054477476ba3ee3e8c82e45cf8666466200ac76b002a173c0d4484d89661bc2420c3770aee12dc82c48098d622e823e3cfa710363e7c43b92268e6b1624382461786ee185a2eac3a50e15027e69e943b1dc1008e1cf8fe2803b150c9374015802a068c0d38907013e2134486889125421d9441291f6802b068c00a8841003a008c07e88268b77314c10582191d1916d61e18e2718da085474b45ad878609021e9c80910ae082491740158346069c4838015095615dc93185b4802b068c0d38907002a4f041e988ef20c2220c47a854324d2213200ac01511dd0f4612d8ebe879f03046684015802a008c07085d507a24a8c8568e230b7616b432883cf1d7e334439a8ea487a30f441e784528bab069c2ea890681df0e6432a80ef0f8d22361b5888c916f395c71148579ca6083474b484190821dac48348419082235c3298856908322dc42084af0966233a420c5cf116e12dc257884091af235c04f88b711ce2394336809f07a20f3c47e845111b523f61e883cf09723af475284171d59239604f88b711ce12bc76288d7813e243432984ab10ad22ee2c684d2916f027c45b8653117522c664488b1192122ee42b890c916f0f4c1e784ab11ae122c24788bb232202dc2b8809f0ca622da46bc66709560f441e784b308a2235a45bc90d246a207c4418fc729d522c620b8ca8913f02dc095488d800a09aa439d26320a5218e002836b06b209aa42fcfcb033d215e2bb94d290a70e34a0746f18aee1bc23d0c29b26491bc61bb95228b7f109464042bf874e26d2061d0550761027e2df809f06ee15dc1e983cf11ca030c3f78fc7032602dc15f848d0926132c32685b5909a49ac44142bf813e0ddc2df88e501861fe43979291013e0cb44318329113e0ddc2df88e501861fe439792b911621fbc7e382bf0ab6160c2da88f511062fbc42686f111dd030e04f857707a60f3ca7880c307120c8ca7080b70b2a12ac246858311ea150c2c945bf813e0ddc2bb85bf01864ae43d18799024916fe04f83770aee53c43f787f91f8e1cbc0c99053016e027c1bb92b9057e007444188b1000216d444f8329252116d63798fbd20ba22421eac32307690afe7d387ed0f36027c2bb837729e24ae40614125895e1652061c3d107aa23f4458858b02d6249a04fc09f03461e8404fc84d0186412c00e802301fa03b400e85b507a20f3c09282bf10ae217c82e875f1f8e49ac4298381201a061419b809f08a619bc2df45b58e220e8432f834f136a0a3486f835520190afe2da85ad07a200741e7820110e640340c283370b7e0afc57e48738b6a007410085ad002a0e041df81dd1a4234c41048d24866b3f1c93540c381860cd431580a1013d0cd609288b6818716b400a93f107020dfc0f080c3066a23bc31592c08e0f4d5418640c3a7e20e049e0837f002a16b40f085b5003a0f3c2df865f201e0d0411c866f0cce18ac2478125018516fe38883a117961c1c2c585be8a0f160c283432f865e17c241ed2f10789030e41e8873119e030c4464a69800a460a3e9d3d50fa613ca13ec24501ea09f24dac65f051d23ae0ee82da8de3133c37842f3852e0c7c35c82f291870e7418648bf838e0b6a45dc4b7109921de0ad940c907312f42ca47a1824a173c45b476b834a23bc266801507a60f3c01187a10b02122c3b5848c8f4323bc3d081a707a20f3c266845302fe26d445f801502f221dc46185391072008c06d88bb018212c467c47a191de0f441e784cd08a62b7438785891f1a23ac315837710c623943d0832d22422dd453447a1870e0e2c385865f112108863d0877b04412b7647588ef0c560f541bb890d10c60e3c19683b11f661e6c47e858720cd29a604e884c947708cc0ef48f791ee129424c8d2891ef39f424d8d2e91d723ac477c12511ad23ae1e883cf099a114217dc2fb1d5d21de1e883d50da7161c29645979d66388412d8cce892b0e7c83a4125824a1b4c20d8597092a0f3c7524495824a1b4c2108597079e3aa433c84948da7165c1e883cf1d45165e0928415084e23ac24a8125085a10541e886791d61125624a8411003a005443b86d3092a061409288f71476049424a83d1079e165c5348f2902f205fc6d184ed0a8e23ba534c20707a20f3c20a84211e7e05e40bf822d1bd6367450e8e6c94770f441e79510936b0f3c1ea915891ef14fc09248ef87a20f3c477822f11ed21de1e883cf2a1d04961e789b5024a21da0e0c5870b4104965348495147608d411689b5040e3a5472c81250ece040c86a817928c904961e78a69092a28ec75382331c4a2b747648207103a070412b8cd3024a4f0251dc9b5079e28ea39ac25b0e692bae6818515197d2b7633a86771f0a0f3c4da84171e7129a600a801d092a104405183d1079e3abc094887694773b1c20b8ea690ef3aec2098ea68e6b11bc43b46d38252)) (q (ReplayFast.packedGroup 6 0x46ca0e1c28f03860a222adc14f1f7a0e7c125837f254a3f648c98fc504d2179c2ad88a9100207442f3839f230a008c318860315dd22a65878509004520061cf837f049609a47e281d1029e3ee42ad8af31f7a4d4407b8801034e05e40518fd901ca0b0c8c985e7254a0f148068a5125b619dc55280230c2614c467188a90aee12dc467839324b64d2429e8978919f12bc4a748a9833225f44aa8ad11f4920060a7839f06fe092c13481d125c23f147de855b26a23ee457980f70586464c2f392a505820f1445481c3254e142430988db0cee116446794cb0e2619341fb88010a0a259c4b194a119c5259e0cc896691b7236c98648cf8cee0394467864d07ee2002467c9bb2692267a454c39f06fe464c1e286690045156e1bf824b073e4a94160855928de233a2acc82700e2008a160c24b029e0dfc1cf82c1259a1e0c1b742c1829e0e7c970824b06fe0f140228ab50cda0e7c12585590eb20dfc0a782c106de0154446804525c22ad41e286710ab5223603980790511156e12585590eb20dfc1cf814f05820dbc02a855b111a15b4245936903a6011422c815507f122361cf824b0ab21d641bf814f05820dbc0c581a323e92006a6694ad1152200463f45b58b6a223410b932a911b311c10d8e1c8ab30e7c0a7824b06fe01149708ab50cd20f120a7c37f06ce1bd400282d70ab222342f186a506fe0d9c00282d5073e0dac2ac826927960f140a78b548ab3068c1bf8367000a0b5416b86f706d615ac37a8559073e0f145ad874901be0a3c1448997155e17a4338848a96b70dfc1b3800505aa0b5c02f86f502fe055435294990bc64b0c9a982c7130d2d56002836b111a09a43348ab496a7005c00680da96a314e49b14b4f853648b25a6c22513b52d260aa8fb096870a6c19982d8968317747fc4b3fa6f22cf63ae88f496731b0c35e85c2966f482c3968616919f092c1448fd7119e09a2393c3770e4e185a59ac15b1f4e3e7a598c58b0e092cbea79905c8fa715ec0a387d2806710ac0194b2d84c209941b74b278c0a1a4c2e142e985d20b9472e4b239bba0b9c6e34b218132024c0124b1ba17a52342474b1380e61022587c6310c1a170a581c68d09f21ab257fc5730b252bf6076845d09622d4a57cc58704e52bde626859095eb18cc0568464802b00549464af3802a4bda578c015256d2bbe00a92b495cf00548af4ae3802a4b1a570c01523ad2b7600a92ac956b00545ca4055802a01520e1c01503852abe00a8b64954b00549144a51802a4122520c015201128ee00a927e8197005406549c1802a44f24dac0152111265e00a90808b8700542e14025802a009241ec37f1079264e81385b108c9236646c8d6109363d5246cc499093a3542452c06d226d20660208a3a8e930114854473980860fd20f4d161062207f202fc1e900be54ca2e6c5f7217115862b086f30ace4df43a443dd8dea15642b386a70d5217a428043158d52429428041e997360c545d7805f0ace1bd42e693d10ab207a42ef84ff0cf22e5c5d38b9307ba2e2c56d84eb086a29420f4c0150dee1bd40f445cd802a1bdc37a835906ce52640f4c5cd27de170c33c8ae70c46264c0f48ae28b9b16dca6e43dd800a2e1c5ac82b1174d0c565cd805f000a1bd41ac836106ce05e40bf82d5062a00f40919143061a24341ee93d10b990f762b385610a5e00141b3835905aa2e1c5cb836106ce0c3459e8bab05d214445204315800a0d9c02f835905aa2ebc1b5856b0ab2159c1348673058e0c541ee90790a021ce42ee85cd13aa27641ec8bd517be13bc59745cd800a173239cc5670ab21404002836706b20b5437a86ad0cf21ce42e6c5cd16b62d841598b228e73275443593ef15c1173683982b1056a2cb21eec5590ad60dac1ac800504d22ebc1638a07062b19e424842c7800a2d6457f825b173d05f6304822d13b500ce019907b2a75017e02f8baf0786167c84e405f800a206402f85cd16b1017e46c88a502fa2064a5f805f16ce01641708005058e0f743ff880320da0c5439c911916c51ce602c80050de64df4367850b210a44645ae43dd8bee187a163c8a507ba05f440c88d9297e017c0c280050de61adc11d89ba80bf236440c817d175e0f74452805f000a0b1c5af8b7d0bee01644cb42c791b220640be8005136a206446c817d114a0b1c02b817b16710b1e0028b55005a17cc39c82c6936b01645ac85f3132f07ac08187ff058d23660c28ada90330f745cd417d87ba236202fcb9b17262d0c5cd800516b22d9c10686f500be2e3c4cb88190a16446c0be499797361bd437982e11fba408202fc00516b22d9c10685f70dea1bcc8e8860d1636017c1638b970ffe1b740818bab138207aa46cc8d91806302c21a818515dd23660c29543086e10e45ff48a587ba2e6c5cb86dd17062eaa3fbc2870cc9174e002836b06b209a42fe888c87bb2ebc2e986790cda404c1ee8b928ba72ebc4cb866d0cf2181c2b585590ace174c8708673218213fc2458b9717262e7c5c58ba708d2109c2758aa48ba719cc11a8207000a1bcc5cb8b6717262d645d18adb173e17ec02c8435005a18bc2e991a5163601cc3fb89b522122eac55788a50db21adc5d388d90bba4fba452c1af03d6229453b87730d661fea557c6f506624f4436c8ba6936b00145ac802d00b215842b3852f121a0b8483f8088932f) (ReplayFast.packedGroup 6 0x1bae0d28848866b0cd444083b10f461e643ce8fc71206226c2bb94f1208e4f5447c88e1266e23c2368c65f05151aae0168259000220dc2acc319036e004c0da833901360cfc0bd8181114608ec44a829705e650b446088bd09b6141488385032342546219ac37306ea21aa15acd711c020ad46e1402d84b20cfc2ac810704b20c640008181005a22544518297285a22f40d488a3112a16bc2e082f311821a9c7d8402d836e06d412c8559030a08ec0c0817b0632081c19a81070026008406c86190da2142c016886d115602fc66d8cd3185632cc65c859f0e9e10d4668402d87aa1e743cf8fc70e521c1c35584db005a21f42c38fb10a5e1a6435886ea805b06dc0da80bf1856330c6638cb3197200b4176812f0bae1baa355c5af0b8206d43558879112e02fca1e4707a7aa2fbc43546d1820e004c01080d90b6e1704368870710da229c05f8cd319b2144465c4707836e0f543cd8fa7230e21ec05f8cc719b20bb465c433584b2156418c8707076a0cd43ce470790da0f542bb87a30f3223d22acc33904b10cee42e8ed884b306dc0dd81b5280e52140bf895502f202842ac82590e0e0c4c7e888a906a20e9435882d50676200400d802101f60e941c3938d0f36206c7f68893114203ac1948d30867720bc427883306ea3fb4396940084b305e430c81b704b220d4417883b07120c8c1ba8813108a151c7338de505da0cea409c83506460e240bc88511ba2057c4218859107e13244094859a08e20ba409c5870b6e17042c08f8d0ce61c3c24886cd24b9096612c886d07124c041ea42eb8cf23c4a12cc37502f206dc0da8851115a0e241918dd118b22e1470e8e53199a0bac3cd82590f211566a4281790b6e06d44aa817f000217040dd85591146204c93b8351074e0b5436688cd12f22252409c8a3111620dc0db801b004203ec075934a8ab3255441b948502f206dc0dd81b50e0e0c4c7e883a50d62222c0758fa511990ee63cd938c86770ec440986ec85d34f2430b400186760ee4000839d07420d442db85c1037606d436682e9067a4dca174c1b7067a15641748b231ba10ba617682e91ca5156674f82e91bb90cee1dc8001073a0d440dd81b50ab2216419d82d502fe521242ac1b7036a38c4a8a8ea08ab315641ce85c1074216dc36681b51c5e38c41dd8e1d0dc238922acc55904120ef419e8ea08ab317041d0839d0b6e1b340db8e5f1cba0eec72986e11cb10ee6000839f073a0e840db801b036a00841dc88a1110a22cc449885510ca15641a089a701f6213c0758d211a4a34c41728d19055e05d46874855836e06d40f281bf1c1d0ee6000839f003600840d180fb073a0e842db85c110aa1b341dc83bd10ce25e4990883490cf004c01080d910d620cc0758cac90ab00041cf8867110e0e741cf8889074216dc2e081b50d9a1adc18f89bb037e21541a0897893770ee471e49a7813615624cfc653013d25e635b831f1d3d0b1e2629204800300044bc88810346212402f85af0b821a9c2b580130042036416380bf291e2c4426290610d5925e60008359037606d419e88c385aa05549a7447f8d6e22b21dfc1b7036a2e6c5ac820d16cd000644083bf08fe06e400d81bb06de2144000447f87820efc23f885119b606d412d8e3090bb335c12d8e2c90a3004c010812301b10efe23f885d077e521443083bf1102004c0108851111a068c06c4851836e06d412d8850911b06dc0da8cc71856082c661485d837206ec1b781a312f11ab644d869f11e111fe0298fd908fe1ab240ac42923391ab61bf86ad077e0f0440a885d034606d44178179037e230c41a831d1c7d21761bf86ad077e20540da81b7034620bc0df8851988e38741078e0e905b3874631820b1ca520560d188328d5b1ab440a809b10911ab60db81b50d5a20560d1882c88ff014c23f8fd88d5b0efc11b4559836e06d440a447f820e16dc009801b133e523c2ac867508fe131481386ad01460d04a0346ad836e06d411d920d030621722acc99f0026008408380d9036e06d435683bf290a15646618cc7199a08244304559a90a06dc0da8559116e043c6318c4704123152356c3bf291e214408380130036028c01080d906fe16bc2e083c102fe4f5c35680130042041c06c801b036a03f493b888c90a316bc0098021020e03641bf801b0b8206d4a0388510ce61a9c0bf80fb111b352c44689a71c46362c74949a79ada042c6c58ccc933f0f0476e49798026006c01080d90001259e0dc81bb070252c4a53836e8fc70e0400981b9036a00843f194b092ab026ca42491f86360ed246dc38907162222461c1b70376230a467c4c30b4122a62db81b70b8206ec1868313074a1b2a446c0eb110d0b1616283b490a306dc0dc94070cce0a2a400c6b1036e06ec892816b110a35249c288668d770d441864559817e214229ac5570c750206570808086cb025c0e482368583197c386414f83de40e202ac1a30ab21e0c0a7839f25c2092c1bf836527962ad41e282c105b20b540e3866d00aa4da444681b511ca42845d48b2b0ab6403429a89a70d72271a2adc5630ad214aa29ad0a10ca6158c2b490b5246a056c41285350eca156c35d93791229156e9bc891e8ab3053c1cf92e104960dfc7ec92a50ab615643ac81d3008e294455a4559873e0dfc1e282c10ab6099c16d824b254a178c0e186690ab2))) (q (q (ReplayFast.packedGroup 6 0x16be0008b388ab30004472447f8002239a069c00101a5021e0008086877f00049f743bb80021a421dbc0012a7d06e60008ae0836f000455241b5800229420d5c0012259032e0008a40805b000451d40258002032a010c0010fc9006e00085c280270094000c02d00020cb400981b7005a06d40d583d3040e16dc2d78b15013a18b2009c1b7005a06d40d583d3040e004c00d85c100424f440dc8b151c3a394c74e917522e6028c2ac8e8f08223a5430084eb163a1ea483691131ba205d428286ac83730004196802c804300041d581ab08fe06a2000c00103462322000c1ab00021f8c4644001805a004c010800110e2036441b80bf10cd06ae0c283bf036a06e436888510ce61d640d583bb0b7a1f2441583b7108920ae1db81988f93004c01080d9005a21c442788368b7b06ac1df81b503721b4442886730eb20eec43c86d110a20efc0db81ab037219b419985bd070e0a2c46d45bd908221220d5c5b70b5e0efc016820710a218b404e81a502f606d40db86d10cf222dc0838411037219cc3ac83bb063216f40d585c110622314415887f06fa0e341d7904710fa1e7426088551f8e1f245a888ed2966064405b80bb018a0504247871921c23102418c3bb0da200b410388510b6e19cc2d7862d013a20c40c081b5036e19e445b83190a8621841bb838d0e0d218645e84af106a22e242ac1551069214601681b7036a21921dfc85107771b44016800107020eeca588673077d214642888c887771b441dd888490a30edc18c86d1076a1e747e3802d036a06dc0c2920d040e0eac1a18673155a1c545968903070a15dca5a826c906b0b1c2b293a284fb195413e4831805a06dc0da94928da321540164559805a06dc0da8e211caa0824748402d8b8206d44308b5d005a15640bd8181067e4f447728d8d1c62377c76885d789de00dc2eb455990c206dc0da8237014200b45aa8ed11206151c469402d90622d54430802d12aa06a2016cb55106206a4430802d16b62d5441887150da20ce442883190b5e17041c186a7106a15625aec861036e06d4a0c940696b706d4430802d296206dc5ad81850ce608ea5adc861036e06d4339823890632184418802c96b3161c8014b55834e0edc464485191b621425a8c5770af623b246ec35f0ac61c2a43ec87d208e23722ddc5bb18a6386c1098e4e90f321e441b4b3781da0b12596c6f3074a3f62593c57f099a1682591cfa710364efc90f8fec962b06dc0da882c962342f4025850495ff2dd45634af58a125342579d215247e1c12577c6830c621a12534c23f008208e2183c06b008217ac5344303860e0c0c1b74ae3825e017438b4ad1854248f2470c07911c1175e09785d6901716840c0880a956b16242bf862d099a1c3c2d047ab885e1eaa557c26304be438a4e3c18901961e0a4ddc26d13674604247408b8116388a4d3c3a30dea401c37b824b0512265c325886292f30ca4061496786ee15dc35748f98b1623e21e8c3d119a10bc61b982f091530dcc454434d87220d32163c583058d24260028b2c8e9f0e4c3a748ff885226ca47cc16b284d23c60028b1491c300148c241c18afe07020ddc1bb164d23361c0875685830e9c16048c38afe47ca460c5dd214d22661ae8898916700148c6447d88fa2bd240cc5e1103122b632391c2915700145ac42e38f460b8a17cc3a305f10bc618d82f091530e247e148a782a24b7a451c35b29790bbe1b982ee91430c8c8f3489b867e4c5244cc36b15c5225e2c58b390e112256151869691274edc3cd40c38186164a446d2cb0fd9222e15081631a91222606a9326906b0ddc41a886101361c1a443c11904d1204e4099290910b259c00046f186ee0e3437883b302163eaa440c377028e5422368c1b703721b4242ac1b7036a4d940c2885490f706042804879a4ce21c2436c57b028e0ca4393486b86f62dd2433c1b7036a330c663820919992196a2a83d290b321648ff485d871a4c72428c8a30722222a421c66b051920ee1bb857d032120d61db89028da30e9c368483183461f8a400c32107611bae29d8b088c2f48ec2d043b78c2e16dc2e0883106322004199838d076e1bac366825910691bae2c39440876f23c42d785c10d4a185c4188801071a0c641bb857b07621e747e38191027a214444083b70dd520d61bb8835070644844214801863216bc2e086a7100223c41bb889b27aa50b47e38349236d20c623f81a506ee226c4248329284911fe30b8377036e20ec1a8838329460e34456888106460eb4823879b11c2206c12c890908fe3fb230bc617105e0e340d2885920ba47fc418485986ee4722428c1bb036a440a427c0bf1119210e470857d06ee06e40da8193016e09a20a7c331029d20fe332867a906b220482388e08c2f185c484838f0b8216dc36581b7037620d418c832906260c3c0ad8351107622649058fa3277d20ee0dd81b5118520d6484838f166e23e230bc61711fe22cc419c3d50f363e9c8c34617871e20cc30b879b1036482c8f488a690670c8c45642598b120962417c5892499204e3cd8fa710360cd2400c1811f6109663878f8c805b00b412c85af0b820cfc353474f82be2d42355c3770e0d0cd69dd93a9246900b6355802d04b20c6419f8181071a0cd2396c54315fd1c1e2bb83b129c21e6c3d180b71f4e1e640cf859501ca12ac0954335866a) (ReplayFast.packedGroup 6 0x3faa60ac56918291ec61259369014601043d84a198786412a2e4c5c91431308e2bb94fd0b29001e0c48006933f3ffc84c853087330e644cf4c218d062bbc332499f933e2ed260ec7e318b5306e13785e704d130664858646982f505c3234c158ace508c1b74c138aea28ba608c16d136a0c0a606c6272861302e21c842d1901301e07a9468980b19dc93081b698071144021845897ff162c9254bfb8aaa45f20b7c16f02da2df25fcc15527492e562a3896a927724ec5ca4bf7849e006a5fac45908ae19dc8dc826d009242525f8c24f265d2e661c18b9897df1844302845897db44bc390867e966316bc59844e98e0613a25f4c4db0a5601dc8644be5a50202848f14be3959a47a453d44e9915a16ba1a3d3d51f8e1fbc396418f88ba12bc25340e38aee2dd4060845d031e0d1c27480e297c31b1c1894b158b162c525efc52f0a5605a48974bdd94ce4f545664bdba36a09b2543d45b030d291654393d514892f667628d3d021a31c25eac6270cfd2f4602390909377035ca0289ba979f0fb422b4bcd808620325e3c189272129de2e48a76978b439c0c34b7d96fa033c0094bc3867e45aa49bd05d126d2f0673b82e51e012eee1c693fe976f19e472d4bb3854a48f25d7c67120bd2eae0b7816d00252e9e0e38758974742bc5264ba18cae18ea5cfc2a70b66080a49dc5430ed624ea3d2c38f0fda1e943fc4b978ed624f25cac54312e92e4e2aa91968c9f18ec00d46478c9e191c00d4b7d96fa004a2b9c57312e52e3e7d2896a9717199433e44838d921b042414b87a302115a00ac29b0d9200525c2d25d0c752e0e03985309703001489348ff8cee09ba2dfd25511fe16fc7904b7f936a02d23a1d181233613fa08ac743022922c64c9856e8a9b15344584b7d936a424a5bdd01323a23f8a34bc4e10d2d2de60b585ce96cf05a45b34b7788ca16e42d886cc96e749bc5384b6f849609a25b5c32524012d9e0b2801296cb01cc0094b638a862a6243ec39d289120d60da81fb05190b1e96882c7106a536443e4b61825e2c425afc3751f752c460b08ad3a16e002a561c4d30cfd20ae561882b12ee2b3c9338a0e905720ac561c1a7153a49ec4bb482b92ee2b3c5af8b11073e092c02a8a610f2a2b4ca0987530fda20ac5618831016e15dc5adc37b03252c46567897714662d6c5888b5f959e25dc3788a9c96bb0ddc9644b5b81de2b4a5aacb5321152cf63138b0f25091e56388879496431c44925475d91ea1d749ca4b1192ee1c44571c10101da34f2528c4bf24c9271e59e92dc8e631cc496e44c389864aca485c6f520850f1e1e38ae28d370f1c34d4143878e050a005c3c700151c5e1e387168ff70f1c3fd45a5878e169238fc3c70e3d1c661e3871891f718f402985db070223341258827004619141158609254e006c37a82c891e73f2c9dd48ef8b3e3ce2471c64d25a1237614b920091ab1aa476640ef896e03ba378c6f111dd232e1cd86ef254203ac1228fa50d620a5245bc81b2665213e0db884e915f12bc44ec45d20ba03d432a84a8911f502c3f74879836a0a3a425d31b07651e5632f88dd074e3f8c912834f0de60e049f98d6525e91d6e1c6949520b915460ec91e116210f3614d833125f90f2e12583a31f7a4444952886303f606da1e4c33f06fe1d5a02ac33d00a90f1e1e4884b0eb621e42bb8a51078e21e42a188f2878f242c43c83cb06960d1c1e688fb0a8e235447c88af0aa2067c45b905d1096223c1e387f90e5e0f543adc1a311950f1e48588790aee0f1c2ca8125093a238c1f2865f17b5154643c85770ebe3e9c7e387ed032606442ca80b7027a12ac9eb8b20879b0f3443c43cb90f20f2c1e6c50b138d0f2e43c8577079623ec26d87950fde151c46a93a316410f2e43c857707960f342a8875b027a539c0aa889c96430494471490b9642242a5a8c58b06a20d5c38592790b812ce62f483f2965b027438343c990f215dc25b83c8964321e42bb83cd079649d440f875f0fde28ec2ca459189661642482c37725cd21e643c8904963b0a5c18f942c962b1b1c1604b0f812e4e7c048801295c3131c9eb4aa5849e09348ef49c78a7a23ea37fc9c70dfd29461e683cb22ce0d1c35748b7896e22da520c65f28391f3e2268f5287930f341e483cb116e03b41a587ce947748d44e3c49d2775255622f801a9207536420448ed8b0e4322473c0cb00260fc428048e580923eda46dc4070812169c00683f691a70fdc46148c98e1e101c8fc88c8916f03b445b48cf8d62145a464c65b0e6923162d48464917b1a7c3e947d98d6a1f6490548b985360ccc89248b787920f2c80c819e912f160446748858d8e14c243fc09d030d21f623080ca8f9f310c3e7451b8d720e4c0af851a90f306940d3884b24f6232a438c37f210521ae30888a490cf072c313824090c31a8400d4855895e25ba428c19912f5213e1258353054209ac7eb8047002515362a68f3f08323d822a6c431084a3ca2077c8370a9a03ba424c82b108b3fbc435479587960f343ca48418746491a41cd4c126b120de1cc84b70caa2ed2418c64d1fd520ae2ba88388fcb31c41078e5e8fc71f8c63b820b1c691f8e104820f18951f2670a82151ccd1b4602593dc8d5b0e9c7f1469182f614c22e1c5e30c66006a000c001138d170600088968103000404045bd80022c822dbc001161d)) (q (ReplayFast.packedGroup 6 0x24c04c80b90df607fc134826f000a481c48492a505862bc460280b5298e46e20ffc363027626d20e4cb91070230ec7498c4303923af431286210ce64b5c0ff8863188221c49ef42a5896e412c003871105491cc62aa85530a591bee04980990aca138c5bf85bc83a7162c99a416f89c22da200ac101002901062d58fde802b001c00a904b0e2220dc33c84ab0aee1cc40e985470c3a03b46ae4015a096001c0b78179077a0f0c37d8381008212dc00a40418ce645dc29886050c5a16ac2f086cd04d609b401e836322860c3200ac6fb2096001c0b783c3106e05e41de805f011631e40208531172222b48b8860b0cca16e42d486cd002a077a456c00702de412c37d83c3106e022c02080a3002e05e463c85312a5605fc1de83810aee500c8168ebb045e16543f6881b115a481c88b87fd17c522b6137867f049e54c241bc4b705491bee388904a83a72cfc516416f80be001c82583810b1a0f0c1de816f0956134c32687110cf219c445682a5176e16d459581d301ae033c5b383108b5b15dc9bc8c588623467c99d8aaf0a61074e1378363267605ac18881e9030e120c8df81d30bda516c97d880e854b15dc39885ac82df412c1e1800702de12dc1528e9282df12dc2bb816f0a8e3aea2d6cb3f131d0a9662181c91d7a182431685e11c460854634425f967631e413641c9843631a20b7c7311315001e080800681df1b2418940e389c21b32022c1c711ae3f12003c0e3008a001c26d8a190c9a5014048817902fe03bc5be899f220e2e6491e8c0d0d1d038e02280071432038c050817909b6025c0bf816f0aa602320b7c6292405038e02280072096286438884db0142025c048817902fe267c60683f70a0214141178b930c224fda01fc043007e140206dc06900da480a022c00720960ef450c838101b601143268867280a05bc41b86c10d92310400d826f115a033c33681872516032a022c0db1432001c0228679229a08fc25588671ffe136c0718531214e441c09e85770b2a1cc43f78fc729ce285a022d04b1432036c0228c3b019e2d9c0c3813d096e30ec05b8c2281b7001c82583bd14320e042c680db10ce097c31585ad047e00140e481f703ea224460882a50cee19c4620890b21c62e1400d42a59122001461d8aaf096e3c2212fc25f09a630ea12fc16b00be219c12f81f72026480c29885630d822fdc871425f90ce4d64189823f046e316c18690a70ce640b412f81bb2a0e18ea06dc0072096286406d871110ce18ac11f914d1ffe116425580e30a621ac42bb85950fda206c3988a76840b3e9456340e39ffe136c10280750a56403c2a985b302e61a9c28140db8b1a134c50c8867209601141fb805f000e136c1de83811876423c1528b5301b619cc00f824d174e0dbca228721238a54142954045801a07242d6949b046d001e022800701c603be0b580970df5038e003804501c6412c1de8a1902d6193433c867110ce501411f88ad106e07dc5c64007800e011407184ab20960e0404b809102f205fc5be918f247a0d8c38888ff0aee02dc2ca87ef1f8e2d6c5ee80ef142d001e02280e320960ef450c83810cf2453411f864d280a001c47f824d16ce2a1c4cf404581c6412c50c858d11764c5c0b583bd0702134c33c886717ea011447f840318830d8c1278311171b1b0400d489589c2225245dc0e30b1a4c5c82580e314320e0445d867929762fd245dc8bb01c529de7f68a38917f0814296483786260c4415081f516f90a965a9823f039616cc80741cb877a0e04a0485ad229a423c06d825f003e513203dc40500f5038e82583bd14320e0438880e30c9a50140e580cf16ce0a9465986fb812232b2152c64d280a033c5b38007014202440bf8b7d173248f41b182a504d6206433f912f18ad001ea0280cf16ce061c003945b038e453488a8b8d1ffe17265a08530839730ec136848f014246d2071d04b0e220ef450c838128c6072c05b85c902d6011403e803d0142500c847805f049a02b448584b70b2a038c3f6881b0c5214c435886c921c61bec0db8c0d0ca6193a314d01323c60c4a022c0450ce6099c2d645c98396412c5a983bd14320e042e4803d014205e40bf9403211e017c4cf801f049a30341b790bf096e32e429888bf288917260e58a19106e18a42e4483796a6267c0c38365222a44722e4d04b28c61c440ad84b71d76151c53b88370b9118a631594bb0c51072e825871114320e0461d8179188212dc65f85310d821b240db81ca988330ec050809707ea518c25b8ebb0b2a1fb440d8cbf0a624e4c5f1cc4117c532fe0488cb98142478c3908f0895a315542a98b9323c614b2003c0d716fa267c11b800504be001a314c45308b2012431483fa82db05b45684cb3987602dc06b80cf0aee2d9c47a81870fde04f49a041cb84da09bc0e58bf6995b05fc5688b7c912b1b0444a4045870205ac0c3804521ce425400f81c702b1316e336823e98b3064c1bd8a66862b0c542814c53839608ea626c58501b6423c88747e98b161fa47ff90b097a33fac5e8826a81c703b4088873d0e7e3f1c3e08acd01c62b1a625c5a903bd310ea4e8e92983b397c76b820d1c611f8e37a864710c51f2660e87e30f91310662084eb09da05fc6d44c419e5e05fc2778d9a9857010ca6f4535849e14d2614d1af0a55309e0388067047d309612583812412) (q (ReplayFast.packedGroup 6 0x9ea2c7c5470b1d23ee25794fe897312e425e896891c31c4482f48bf9fde04920ebc64b250d055e351815703ad1e4e45f852a80171e4c00548d181822342442c0c1019224ca32ac0ed0ca921c633988fa907b0e4c48241258aea0492418c03921fd16d61e185b48b7f1c442df48198c962f52166c2cd17011f3e22087ce860f0e744384225844a0c1a40ac00710551fa61258b9c8fc72fcc470414f8746053a037c06f236506ee08381ba8dbf17a458142e386ea0b8a2e0c5cb102916b61c692e48ab30e0c2ac449586ee1aba22ac0f524b50e662bb837701850a9625784b31509097e82989f883ab0e5c60341c987164e3206bc463299d01ee1bd90b2802b4f9c0c94007a0960e0400a800700aa4fd443e807b147e1f8a03dc39f0496282c9a8800d16a63092003d04b002a0e7c125800707021c4403d88310c9a033c431826b268a19b406b8337022a12548459369184e396c8888924822b092c08a40d79062092c1cf93450cda19c406b80cf16ce0e04326826b10c601540ea871b21160a1c9b486df03be46042d581c91109075633686710cba20c406b838104961934135886300aa0e7c24a8b4d054a46040ea850906de11544a9896880f7412c00a8711073e092c003948912fe01ec59241d5a8a24d420bbc05302ee1e0a03dd4130fd90056003904b070207540808015067a05548068b3b10fa20f40e3897f158e4cec3f2817900f62fe442a8577073224f203dc25f18f240b41174015a0960e0459d887d0202001c0ea85770b5a01ec4c784ab155e2154326939b07ca26ec0e48015233647c203dd04b070221f4003810103aa136c2c583a11796403440c87e927e616fc0c0817b00f6192c31283eb0b8214149e685bb124516b659d8007209607542bb84db070224fc2c58bcb201a196c2df817b0c96480c8138b3f09561a142d685dd0bbe203c5a94b3f8aee16543f68fa720ba24f259dc00720961c44595cb9712fd2c9642a8594955f24ec050862b1ffe11624c7c5950fda3e9c5cb898e927f2e5c49f8655172a519a49dc0a10c561b7a32ac0f5127d15ce32a891083ab0754003897f0ae624ec2c987ed103647dc49e498fa0ba24fa4b1cf1d1f0107568258711070240341a08aaf074204040bd8181067a20642c58bcb0b7e1c24379864b2096001c1c0858d12463b444b1862500f61a142dd898f098a075428f8c4d0b812b1e488876b12491f963f28ea0955f162c82f8af2950f08647184a7780860fea50ccdab042236024c7cb870b7522ee360942085fb40b4800826a800f412c00388bb131e0bf441887e3236601cc50c42fd931e412c00388bb0376282c5ff88cd073e092c1c08827092a197417e887d0a1214c42b090ef26ed28fe50c807328a646cc6124a19919a05ec1c0887d00aa0e7c12585310ac21c6c50c47e3919a0e7c1258381104e125430782fd0fc6015443e93510a1214c400c8a19a88a4d741b74a0ba8a62d5402a8c24931f22ec825800707024fd22dfc6570b7d120632b801a84bf2064326838110fa097c0bc86850d0245dc240481987020614806455b9a6e043463544818ab614c212fc64d04be0e0443e818502f205fc1e2900d23e214c41ad835d0ab609bc33e8481103208bca2f42b3856613bc51f45cd842217324c5c64d243523fe0bc817f247a2df245dc00715c522b6852927281c7038c29843e388de0f8a38fc6270035170660d826d03aa07fa2dfc3a10b81156e7ee860b219904261ce890a81d3319c0848cce81cf03a4073871e83970ac4a854007a096001c125839f039620c49a281cb2096001c41880cf01ae2d9c1c0824b0c9a09ac431855b00aa0e7c14386710cda1c6c845936900e61b7c0ef91810b5607249e28885066e396c25b85bf137122161259097054e14bc2b4836e8dbf0d0411f455b80aa0e7c1258381104e125430787e31062193406b80cf04d60a940ef85ab0ab604560fc811511220dba2add3510a12006415390970ab60dba152c24b1fc207c40da941716f9072e8258007073e092c1c081bb03960cdc0b5890b109e0a940db82c2854b001c0e5904b066e092c1c08055104e2e74338866d0cd24f3c15241cba0960e0400381bb00aa092c1cf83c303960b0c32586730cee2d5413489090d1e0a9625b8ce28397412c1e18007037601541cf824b0702209c24a860f0ce219b433482a51fd6218c1358b53169a4d4443381cb0d1e1a4c25b8e931d7a1b7c3728f76909f07ec07742c384960e045e842a5873e092c1c0836f0cd2218a0ddc053017205de31e9130822b0a8c0fd884e802b136c9d28153029a05dc5928b7c800f06ec2558015000e412c1c0858d077a0a9408084c50aee221403e817f02f20b0c05b81150b292216262867907860e045db85b5233e4cec5fa935702d646040aa8186906f05ac44246fb8de6282a0ddc101037516b62ed93d88623100c30285308393154c86741bb896e412c1528711077a0f0c00a80070702072404c809302fe05e40dd8b7d0c9a138c8c7857711ea07fc3f687ef04de3e9c7e380b70b5906ee8258007002a0f0c1de82a5039205e40bf8381058606ec3398267011506eea0180ad049a005404c908f20961c44003838110c642541b783110df614c434988370cda189431d81ba906f19fc2288fdd0ffa460237dc0990806111c33f86650b52077c9b38ce28587) (ReplayFast.packedGroup 6 0x26022a0c29b02ce0e8c5a19163030e4e2c99290bd112205aca298c5d0a821a8441a81568a8351c48018b0308ae24642a094ca960719e4229862c9233060c22b891882e30a6c0b38b03029501d60088171264a51bc03a90f8936f4c944db82d89c7f52643164b0383162c0a4dbd471001a080a475d2af051e169ca38945311d517c62c685f1035126064c39267124524664db891924d22602561c651158538f62a985029c7329ec8798acc9c6b02640c3425f84be2a4a70dc679299528fe51f895a9bf3150c4f84deb9bf23dec2888f6e93cb03044f24821a4222ec492d88211891198632f85830b163b0c35e86c3005a19842d786a307de3fea404c15b1011033612880f708c2033405a4ddf8a12276c6e8c6130a612f9e08e812317ce276c58d9471258924fe14d893f000a0b5a407c583101e541c24584dd0059371e7b78df90a1e3d426e1d0252219368e20f8f52896f12dc4ab455b8ab63aea6cec55524392a1e76b8a8718e1366e638943f1dad36361b183551b17526495d4b4d969a4d426b6cdf50a2a3d1a663c363198e22626b2c37f0cda47bc146836304a61824a4c801a90c30df42bb819082af4f0c0ab88609ac353ac49840e381c614b26a5c251212534f626d93b89a4b2b349758a7a91c703544714bf197e203440d1882a9a0734bc93789e8995b164450b401d92e600744ab4bf181a2068c50b80d117e2001c1cb876b0caa067c3af8fc71929306e2a1897293fb151c4fe4bf9812a306a5f8c33d0be12cfe7d488008e5b29ec4508acc8b2315d40ea40d181a20a6450b44959ffe1e4a068c0d128ea2a440ea8a1680e701cc90140d181a2285c24a882b0b2215dc265839701ea1d6c92d8a0f2922193459f45918aee0e5c6818ac8892b034454e41c99a52164454440d18e5a285c2c680d10e2a07241c18815099619348fd8cad2a49034650b872d0b16463c0e48383102a19348fd80d517e203440eb89b5099616bc0b49303219234920e4c577092a34f45fc80f520ba51ac7d384b30f3607244ff4d3da0ba3e9c3cd81c91a5f150c5064d038a861152396ca170e5a2fe46818d298a8e2a22396d05d1f4e1fb43968a989a4b32cc40a4d1f8cca180c3424d038aee304e1cb8454806301740184b3b917e414a596c38d0aee150c3969461073231243f7805d06463f1c0184a17943e285a519c3230e0d287e50f81a3067a24f45968a39146614f440a8ca294670e6c49e857724d232945194b2d9676328a519c815139d287e6818a250a7a151c2a18a33145628c45fc8a2f1826287c51c8125095e1fe473a872f0dc20ed250fc38d1172287c19186f106ee2cb449e46ff9f4e206c37f4d198ea61b849c141418aee3292018c37d29d602ec0c880310281343e06b801a9a07259c512443b866605ac36483130c2a14c2041c08307fe10ea67fc5b324311a5634a82a693af030405f89d6999f0ffc7a34a69847229a4a2c4cc7839e522a652c53d19492f065e08df48b1f12cc2c74cbf8a8e0e6265cc323147932ce06a864d29522222656c685049e180c3324ca58d6a2ec2559c5470a862aca47dc8fb20a5328e93389ce992b2854935897e990b15dc47a49b38996035432689b311112eb6388865f175931ee36286bf18bf00b44aa48e78b06239a628c4cb03b5084e1098d1e92ab123c82083ef12a9313e6278c511c9a084c70c4c579816315a008c011001a05c2627cc4f041a086462f4c4f9d16082c652421b8436313c10a82171945313e63d82191e29086e71c8e4b0436313a605cc8518162e5a642c427086610d46424c59992a520c2108c8a98af53bc6494c4d809a0fda621d10b04792e160078b8498830604a15887a984f411478f40d181a247aa0f4c1e90619301e1919298967f0f948c84aa18ed62a82588c0f724e11aee1a986ba85430a840a6920e8e3b1c743c58b6a912714fc8f6484b8e82387234dc4c707ca49b21f8c48f09220fc423080128283050458841b3865206ca2d2d0f9062d070e1ad8363053e070a1d8c89307610ae659f905c85330ddc1c6884a8287050c2d2869b05320ae24a9c377180d22de3cd8327916e254a15dc377064d06561bd81950d3e0aea1b2c1ef273e1fa419c8364984741149244c1b811e004a1b2c0f901ee0d94009414b829605440094c1186724fa24ccc3291f6922f626b8539117906ce1968998836306c40d98790980f0cb47d943af865a0eba26cc14309b12fde2bf850287970e0c1e5434d869a1e6c400c38b100106e60dc8fbe97eb19142d744a5894a333a589cb13080d2f8ea408ddb0d092f761949046864f4f54193912097ab4dec8294bd18afa52ca5e5c59f1e052e5e7968f65085e3252589cb13172b18345c8d01305192e1e22d860708a52e16006810497033aac66d846b1d89098613088d684f747f413d465b8b4e196c04049e5929e02fc4f24b7f940e495c4b74b4d84a2004a59fcfa927c92cee1c0900c86630cc49ac4b25a0aa04921a2c34516e9278e8c389e295e31bcc1d392e104960e0c15f921301ee000401291cb15e1075625781d49607094449f4aaf8f063ef2542c36306aa0b6251fd0531259282e1eb84528e473b0c391828c9377197486c498f83de08f24a9c81b1f4e4efc19a815b260924fe1d19082926703dc07c8012822b001408a49058b1616bc16043918b162c8213dc39103ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f64b385b502fa1d6c518417d803a065c15f865f04860a34354817d14f6074c29e8ac882fb078c1bb838d05c20a5c18d891f05e21c1c3cd86dd0db205f460f8790832f0ddc0cb46ff8de2007452f46f18a86259a357c81b276116d61c688808a83027444f94ea8a6f4f544e94147a0a621845468147148d146e1d283168a33026c095413782b2062409b45178a22375a25cd2fb200912862c1856f08c2239a24fc8450b29125e442897088ab37dc7b6850f1e9d0ebe2578ba486ff475416d430f8022539480580e08327226431d414f86ea0eba0a4c76b154504762bb8454803b0aa400e8a1f17e202ee2bb853d182500c629e8454803b04740c98031003a0e3427382a9271a02ec3cd8b3522a5047608e8193006205240f9837e82930474091c497141d04760c9803105520074273918f023a048c05dc577071a4e343cd879d0f463e9c7e387991f3e067c7d094b320a61654072805d025e02dc06280bb095605240958745012a023c38b8013019a237a08ec14f0239048e018801d03260c3c7cf815b064e048c0aa89e91142049450a8661140d0c9e04d9280861f3e9c3cd80748327007401881a3064e127c08e93e70942068c2bb83a306660a6c0cd87ed0fde4edc7e38aa30326414c05b8a91099631ec160908d061e488c0fd802c894300c40d189f6831f0ffc0c743278062068c250849f0062068c00e89f70aee068c0aa83270b2634a49d284b7824a2a42193c7ed0fde0c9c7e38aa320a61984548449f8062068c0f9849f09432a740ee8a70893f007401881a3067e026c0f989f702aa061c0ad857714e20e4c0ce8c490ebe34a47e393a5079b414c548437f8aee048ca788a0e82471fe439783b5065a261a08ed18f02aa0a6c19983a302ce05ac5bc884f259e061c36086a30246025408e88990036004c1478637016907ce19f829b03de4e7c0b39447002603dc1288b9c833753c454e407587aa27a2018c58d207a15dc018882b03e653c2018c58d035215dc0f980310b2a150403a814f231e007419f815503361d4c64a837f0eca20948f484b686ff4efc9dd815b01ca061c04b80a1012212e400994eb0a6e2dfa0cdc54100ea0cfc00e81550336499c4bf41f38b1a06a400e87ef1f8e1fb403a833f02aa150464a819b873e0dfc40d8fa728260cd40f983cc806315dc01888f5126100c603a833f0fda3e9c40d849f105600c414d83a303de4e7c0b3830d288e004c0ad825127c6066a018d18700621504a7a89ea893f1fb440d8075029e27dc4f485412949125e4f481dd8a7a07721e6ccc70d422a121e4c9f913e60d2e1cd8ca484070e348298d19208d065e378838d156625d404e8707065a0c8c28d91d3040505761c686fe829f0e8c1e6403193c627ca00ec01d079224c40d189f727ce15dc69786ae803b15dc2da801d03461cb454c81a30b261fbc7e387ed10363e9c463814f15460e6c93793bf2776482c018414f8346164c3f78fc720a62a4426594c5027a1fb43ea865f029e074c1998a9d09ae05741a5924f032e49640ad91990d62145c24b849f1ed1065e0cb84a10a310576199829b1892496c0ad80e523320afc1aa945e829f197c1d381a30b261fbc7e390531522132ca7580b714e20e4c92d80e502560a340c2809b17cd00762bb85b5079225cc2c987f90e5e1fb43ea815d029e257c2a0897f27da00720a7c33f108e2cb41ea814f12ad1cb61be86ae8cbb404c3e345b58b6a0df41e48c1b03462d8c1c68543159a151c3968ab123a60ccc1d8832d138516d61be83c90a82306c5b1838d0a8614f42a38ac9156222e404e8a3314f515061bf833d268d0f262a081070791150608385770cba499c29e874f10560e7c1e68540879349a41e443cd83de1ff21e4c57700ea0f2450a83cd1a050f262da80750e220f222dac6f10b69053e14d814f10123f423a7c6f11bf101d603a815d0aee1d3c0aa875d0f9220ac2a38969274a25bc42a88728f9314f40ae475d80ea24c23a7c0751836057203ad267209601d42bb875d13d119760ae904b00ea499c2bb85418eba15022a5c54313f915062a189e680eb0cf41bf854b00e9057632e854100ea0aa42bb874f09ce05542c987ef1f8e257c1bf833d276a0a6c423893112ae3584430839301760314624925b02ba0f1c9ba474f8cba15dc2a0807512be0dfc19e85930fde3f1c498897310c204f49da829b12ae00743a7897f072220aa32ed2690a8216d403a833d06fe4ef42bb85930fda3e9c14d85f1a72a27a22dad26913ed152e14d93bc8a830eac8254537816e352a03ac075067a412a28dc5431389080e2a18a7c83bb0e4c0af851b0a9631220b8c5090406182422c4075a0960e7c0b8858d205e17c43ab898100ea05540a881730a6e20d472d8bb70cda197414693931706077229bc5f10d9e20ac29b85090a7a0bea29bce5b23161f2429b8d2483bb0e7c0a58fe704a20b342da866d267101d68178757073e061c03a8169231e150496786a30d4206d40ee9397169a0a346b282531a7a14245e78ac283bb0e7ca2980fd264a077412888a3247216d22a0c5411cb619b4475939d051920d6284853127264ddc2d592bc8cbb0a2c1b18d8d270e19fa2e7c5091ba2080a03ac011264a0d6c14e80748a8326dc10183630cba23aa0b8d04b0b1a40bc3ab854102aa05cc0b885cf06da0dac49f8b4126a6) (ReplayFast.packedGroup 6 0x281c0b185770732030c00e800b190a1fbc7e389df02fb0f94a738b5b027a02dc0ee917b0bc612e2005c00b018627fa0b1c299018624c2005c2990aee0e64061800b1056058c47c85470b261fb47d385f11261058e2bb85470b261fb47d3817c80171bac3f687d50f8a3e9c14c800b0186058c29d893125ba03b41ff871119464ba41a7854f119d05f649893791429058e37587ed103653d450a40c3a4ce002c1cc8299058e05f400e81631056136c06183a10e220e44470858b289e12542df893b0c4a154460e8922818715dc4b780c320a5058e29e816312dd0b1e1be8577003a0e640be8299058e19240ee813d032207240a681530a7a20ac26d939b214e1a9c98186f51a8e12842c592670187030c4bf41dda2f64e8c26e86a682fb0a640be926712d105f6528837d0aee0a64005849f0682151c0e4813d07a225fc0be893d07222eb441581ef03ba255a1e8c5930fda206c7f686b107a1127e528837d0aee0a64005801d1292248c2a3861d065607242c9813d0fe21ca437686b107a225fc388834f02fa24f21e8c5930fda3e9c1cd926f194a4efc4ab882b02b60cdc2988629030d0f361e88e2287330e645068399003a0d1c4ef4399a4ce0a644b99267003a0a641cc43c9881614c21ccc34712910a9644794c285433bac78784f11b250a660d1800a84bf01c40b841c98eaa164a0cdd41322d1058e2ba88fa828f178c35340f382b60ca42d640958a7a25e203dcfa70f36247a00ac35127f5002e00581630129002e2c681a902c6066c00a80f30016066c07b80f90196051c03d413ba14e441a03dc0150016058c07284cb01f215dc6948a8924b60e4c5388b1502762a7200ac01d0016058c0cd807b0aee03940e48197033e496c3af8fc7002a064405b813d0a8e2b8454441c98016058c0cd857701ca03dc07c80cb15464eec3af8fa71f8e1fb400a80b715c207220cdc163033607561a38a988337058c00e8a4c832f0e6c1cb8a268277102409d4147a74a051a0b1c377001603947d6414982c60a820a3c09d0d3504ce04d9284824b12f424f400b8b1a002c0d440c38ea63f1c0a394da80eb2a440ea8a248017002c03a8095896e1fbc4fb8fc70799002e005807501860254079c57701e6131c512888d033503ce2bb80c5944a05f4544409580ea27dc061800b0996197c146819700ea00745268a8909660252005c577029201d406184e7003a097c377839b001621bc4f789d3024a12bc22e837b194a1fb43f79469174a1f347d38fc701e603c435993bf032204cc26c400b86fa0e6c377857705321654a348ba5176a1fb43f780f301e2128c7d381b11f8e49d49df94eb0d0e144c09980c500150a662bb84ab028e0a943a9854084bf097c45f8a92829301d414c814914490c6e3b58a20853301d406180cd0aee0a644fc839b079214dc4f6854709662bdc5d894e302b61ac49838820853315dc06684cb003a293404a82990a6e2a8c0cd81470fd90a662598a88828f3e9c40d8a3a812b0df42bb801d0b2a1fbc7e394eb032202dc0958147030a0abc749407580ea025414c85911676273a14cc299145d05762a38a4e824728a43b58aaa812b01d406181230aee05741c6865f074e49c418d8595095602547e3879d27fd0c6e1c687f90e5e4ffa0aec01d14b6049400e87ef1f8e414c4ef4123824601d4267809d025602dc1c6815d04070dcc194870682bb00742bb94b30ea63f1c3f78595024a057452e412380ea048c10183990a8e27ec5008b252821080e1bb8577071a21345ee838d1556329419494110cba2a9a091c01d024627544f085470b69048e4b3854714aa080c527407581860074265807506360e34357809d07ca131c0cb926d08b6114c5c3880f00ee189446086a70d1e13749d1813d0a363e847e481228d5f1abc1cc86f10dfe1d6c4ff46ff8aee05f2378c54714550e661c6832907311abe00e8a170eb6277a18dc01d0186132c03a80cd0cbe0a341c681970aee02547e3879d0fde164c9ff854714a5065e04e83e5098e442c229407580ea0e3400e831b013a065c355876b06521d6c4f04197942e065c51c431b86361dac2bb86ae863715dc1c68a170de20c6ca0846f1942e28b41948cbe8d5f05f43ad8a0080eb132c06180cd071a0ddc04a87531f8e3e9c3ce8f9f2522056c18c86af013a0f9429b8453170e442c407910106264e3403a46af8aee132c06680951f8e1fbc2ca83770f3a4a443a9801d096605747ea465d8f361974409413b8966333a04ac5771f4252cc09e80b70a3204ac047809502f2004c15084df02760d6c1b19350898f027426383e508a61bcc26d858b274a14dc202814d0a97062c2504537813a0f9426393a508a6101406541479c4604ac04d91788187030c0a38a9882fb0e5c07a84b328d1051e2a180c30aee00742c987ef1f8e05f452489f116b6051c05b84cb0a3226ac62881bf1c4905f606185770b261fbc7e3801d02fa030c2bb85930fde3f1c00e93d513a653ac05b801d0996030c2bb85930fde3f1c0958ebb013a12cc522417d828e14da061c17d0d5e0ddc2bb838d0652030c383809d0a951abe00e86f113b116d61bb8577071a00741cc859306321fb43d293b713a105f637f8577071a05f49ff831b86361e6a0cbc38d032e1e6c9ff419786ee15dc0cb431b8f460574a394197871a3e9c0cf86af2a45)) (q (ReplayFast.packedGroup 6 0x56c7d3877d033e039460889c923b606fca258b5705f20614265824304ba04aa1b6c2f315010d4e45e8aca869f000419482b914690d2e0d2815d06960004a7b8ad4869700041c68a65271e482a0aec001069e0d2c0d28a1115aa0ca41b98001071a0ed494b879b146a3e9c125815d057d0d3e00081a514c50d2e0d28347000253dc56743478002298a19ace9d0dc23b8a18ec31d12c63c7478b86e11f290c7634c86db1e3a3e0c3738f188637162c1d382c10516094c2d742a598ae302c1528b9708563cca152c437296d09ee00086a9184d097e6318e93021e3332101c10d1a61075600089f52886292a0e4ce951d2e3a3c21680011d2a3a5c7478d870f4e13b47fa41b185be2e420cdc0010366292c19589ac8333270c34f899a832f462400d418f831e3a5c3738ec6831f1b943718e9482fb0004611414180022a845114139874607e487c8166824703b49af40bda83a07bc19c8c0d0369022632f83a703de0ce4420947f05161b141288b3d1131020e0f793ea80ab0004428401d80020662003c411011100060038001003a04e402a904a80170f2c1b684a0800f05042bb834b000e048c5334007828214f400080070272002c1258b090fda020c0cb904a8107050458487ed1f4e048c8c38a82800f001c09c83a30016092c2bb837b16121fbc7e38b5b016e02f409c8feb024625fc3268afe800f001c42b80070336063c424814116121fcc3df87ef1f8e1fb440d8577001604e4548905b02fa194c544941d097e020c4d7418f828253dc4af40078336063c58487f90e5e1fbc7e3800b000e04e42c681230e2a05042bb837b15462bfc19492f902fa273455e8b1306720ffc77f419b824615dc0cd85930fda1fbc40d8fc702824f5471c419b833604e4005824b074602f20cdc12302820a945664197873e504a0a0c00b0002205209cc0010016205409c8197073605020cbc123147104e609c893d0ed6063e091897e81a303b4068415d81ca468a091c0010246412a09fc24b07023fac3c18c18827315dc4e3412380021c440058007105614f4768411d818227ba079d395261629ca068c0f51279031e6ad8d570a1a353a062c4892125025613d80948177492c2af8553069e1afc32f8163005a4cbc33e84930bbe020204ac31d11b901d61a994e88003068c04a80c5001601d40798001099e02ec0ea8a4c818b031404ac001013a002c03a80950cbe133c06886ac818b000404e800b00ea0e34355832d018e0d94079899a812b031400580750496047404a838323f6048a04ac0c5023a163400580010e2a0254091c57715460e6c5388a910d6e0eba08ec00b000202741c680c70d560c8c1968a4317862692062c00b00ea092c000809d07460d94079811d018a133c05d40c5954607545248543017902ee1d1824b013a052405d80c4823b0e3406386ab065a266a079c38304960ccc2ac8005110e269a068c24b057e197c1d3825f0c5646b440c84590c8a24146e140c582560a240fc8024817703e407b809d0196052449983ed24da141422d816b24e623045c94075834601d450b80bb0272293409c800b0002031403a8a17072e02741bb86ab06320c8c19680f30c56219c656811d0d52298452d809509d2034478e86e10dce3e5208ec8e314ae23e451e40f3936616444ca40d18aee072458b8c4880eb00041a3809d0aee002c0d180c71532238c03a40c7871a080a062c1a30002163438a80c5032e285c005811d0a7a04e404a84a2818b163438a81970002002c04e82a9040602540628a270b222a4a062c76b144902564c589b280630ff45054001818a002c01880010496068c57882bf01ca294c1bd8a89071a2662018c001034603140188095018e142c0688a52818f2a2455b883314e9025600080c5034600c451580010aee03140d1837b072e02542c582a90daa0d1c5448a75156203cc5dd86ab052e43243cd809b0d621e245b589b8812b2a2404a8ab68063031c01888b914a500c650b8577072e00c455b40c78aee0dec1a38a2b072e2a2404a8ab111f22ada062c1a3000203142bb85470b261fb43e28fa70016092c15f80e528c2067c1c9824b057e03945388a41162a127c54e818f152102f62bb819a8003068c19a80c7157a000453a88a1151100062bb800b0736017c1d183652036444424f87ed03f607e405e85930b2a00048e084af02b9031e0d18335018e2af205eca89017a2aa2063c58d0e2a0cd400580c70c9a0354265837d096e117c82040c79fca0c6c09180bd115e285a05ec8a10aee32941bb86ef06525044a7087270b5a3ed43cd80bd018e04fc02e90d103622b4a19ac1a3018a15dc005858f09661fe439787ef1f8e017c19a8aa30aee52cc1ea80b715062abc53343358a8e15dc005858f0fda206c7d3926f20360cd4a7a901316e61f1c53f44b38ff21cbc3f6854709662eec55144b3801615dc80d84b2896f132c32684b6818b031437f8a16896f347ca9240c5834615dc2a385930ff21cbc5dd80c4896750445b944a394b622bc53344a18666156224fc64d11120b1c06a9192892b152c47343f1820e27921e8c58307e10e661d19244872315fc405437d899632ca163c9b318a10a660d1879483bb199c4384197871a065a0b1c5b10cb504e61548bf0824b04e434a40c3881e2f92005c0c30aee0a64005801d126204944ef400b8186) (ReplayFast.packedGroup 6 0x1c438a8323019a150c03d81910ab2053c2da81550daa1bb482385930d0e1984331419186ee0e2457892970d0d053e16385f1029e1b542c9414f858e0e240a7879f0e521e747e3857b06ee0c8c2c586ed208e064434386630582197c1d784cb0d621af49b5802d28b901ee34a85f100e21c5403d853a819b1a542f880710e2a14ec066807b868e0a5c1638323071205742c5807b0d0e0ed432f879b1f4e1e2439180e5033d033604d82c70be20c8c19f80cd046e090433986d5076a164c3ce918f1f8e073c2ac8b99111215c20e7c2c7076a1e6c7d38e990dd6198c06981f1234603d434340cd867e026c38a81cf019a316c16385f106461b541da85930f360c6c171cfa70d89033616381c70ab20dd40e685f106464ae43cd883d0dd63e9c2c98663231e03340f886c4819b004c06686b280e31a5429d85f10e5a01c41718543058e0c843a0883d0b250b8e03882c70be2026c19f83230e82164c35c815f230e1d843c687d705ea224c0f1937f0a3501c616386870be20e24376854301360b8c07280710ab24ac43cd832327c901c619f9115229a01c4a4d42e38be21a1c3768543067e026c82e80f50eca0b8c2ac9115069e2f0c0e388671ffe146c444832307ee350461e84191a7d0b8e58c82e28ddb0ddc376472d8d2a0b1c2f883470e5a164c3a0868700f70b1c03d905c8e832ffc45085128e5f092c090812710860d4c144472d8d2a0b1c29d850b02b91a560d1853a8cbb02cc1b74551818219742a844f18ab202dc060826f0d2a198a274c4f101d613a2376cb3f20b9163e22e84b108e1120e5ca9132862f163c24183170dda3232393c5ab11f91c7e6cd874126c91c5e67f90c08e0f1c4c38885128dff0a6c1d1808922c60b649c5945f11221a8457345a58746169232ec0bf0192197224bc257017e125a37bcddb293d1bd613888d2823b02fc08e4271918601347d841d1a796074413846f38c461c7a378c7150d3e48aa377c6ef0a2515c609e8570836713b40d9427b8e2a09ea10cd4031789084e02190d2841b41341fa8043030d082e1068c3f1a5a082c691420d842630e41068c368427086410946ed8906107464e46bf8baa2bca241c58f062e10cc20d8c8e862f10dc21a8da280ef01dc18b848323f1163e62c94830872108c7a4456393121dac4d8454b8a1a143c705453d9cd6083425c43b9a3720b742f286be86d33bb4782846b19c90d9e1998afa867b0da455242bf8a72135c3ec419d8a462ddc2b740f9a9022f6a033c1a700ce0d0419e818501f206742a140f980ce0cdc8b780f8833b2ab40ce800d112103e60d1836903160e7c14580b980e203f2033c1a31fce0da41ab8563073e01c403380f90eae2c84389828b0cda316c72d80b90a824444a6c40b981722b640d38b010a79067655693dd253a2b62044c367000a0b52005c3812625000619681a907460c640008b150cbe02240ae8b1105362bc40b3854b02960ee47d3819f033a03940ad82bf234e0d541b4938b15b9000619683a3063200040f9829b0a82476400583b90a95000618c80010dda0d940f78b2307720ca42c746ed865215d2375c57d01920b1c2f8838929c11b6e2ef85e50d091b5641985f08d7f01341fd4537864a196a0f2c53703ca196a12ec25d0d7d1b1682e8686811f023c04d82008d7f14641c6866306ee4b4c41d45719076198a28cc1a3058d09761eb81a3058e0e341bb83b303460b1c1bb838d09961e6c3ce8fa71f8e06440c685710af602dc8d1819d0b6a1234072815b0aca118428c887b04ba04ac8a98bf88d671d6c34346af889a010c1fc43e384b60f8a355c42b0d5506ce21687a70f0e1522000c00103651ab600088828d5700045a5469f8002411234dc00113451a5e00093108d2b00047fb468f80022402343c0011469198e0008ac48cbb00044b6454980021522260c0010981196e0008a6e8be3000454045bf80022a5a2dac001159516b60008ac08b2b000454d459380022b3a2c8c001151d163e00089dc8b1b000452c45778002292a2bac00114c915660008a108aa30004502454f800226322a5c0011309151e00089ac8a8700044e445418002272a29ec001124114ee000897a8a6f0004511451b80022ae2289c00115a913c6000897c89d3000451b44d98002284a263c001157512fe0608a90897b085c1088e1889733a2c72682091e2d12de03392aa8967167c22d41199736086456d40f7874604643c1824b283a128c0da890b01ee099433381ef067208e207bc33901ed12be354869681ef1fa4a0e81191482128c0da82a304da12bc07b930901ca07bc1d182310cda19bc315823328424744358951f28362e3a257c11904da507425181b505461fa40f784af046235241b28fcc895f0464a0e84a3036a0a8c3f481ef0672352411f809b1f99128e3259434822f02a408b940282331fa45aa81190fd10d161a291fe893f1c3c82f43cb8a5a44d429743af8d86198a1d3c1b511320a3a1bec001034a2a7a1b9c6f50dee006a1b6c0bf0182260a1a9c35122fd0d3e1c1833f2812229c44d8623053e06da1a5cba725de3f1217cc15d058f000454f414182ba050212ec00114c627244d982c7289628420aec00102ba0694567415d82ba06941a58001068e0db4000834706a60d1c1a783290de6095c1c28001071a0dd412b83b5208e16b43cd879d158a))) (q (q (ReplayFast.packedGroup 6 0x1a140d08714820b035c08242f39ffe185403c903e858314842938b6880cf019c27b82c1000a013c00f82f3029a02c65f98079002624cc058853b056e15ba179c079000a013c5f982c100ce13f401482230fc6041430a8079200602c4161d0e90639019e01482230c2a22940c38005009e2fcc30a82c100f2019c17a82f280cf00a4111804f2026185403c80671ffe24cc0b290028583013c809801f0052088c30a80790afe13ec29d82c11266400c0b2887e858300a41118615202613ec00f857f0a763ffc033c87f02d6443200fc005009e404c21e8029044617b430a88a5020e0b0461d801f07f6019c161430384ca0c0a033cbf30c2a01e417a831b030e13ec06580b1200642ac37d82b700ce06a218dc17305e615fc18bc00b03510bce28191bb05e50bd626d910c8587007c2f6804f07f600145f98615114a404c21e82c11876041c03c9069003a0adc16182f3a05213e2161cb492219007e00285ed009e2fcc30a88a5202610f41608c3b020e01e400f9069003a204415b82c3205215ba161c005009e404c21e85ed0c2a2294160801f20d2007440882b7187615941618bc722190b0e0278bf30c2a2294809843d058230ec03c8013015e007c83480290446041c16182cd05060402161cc3b030e1484886401f800a013c5f9901307ca1854452843d0052088c1608c3b038e0bcc00f80af01620564161864d1b390b0e21e8c3b020e185403c82c305ea149c0c342f596d215bc23f8581070206a2179c615114a10f461d810700f203f2161c43d221a30ea160c107009e01e416080a90e36004a160c0290446013c30a88a5202610f4101855b0fc61ba469c8c6d021a3af215bc61500f22d62101ce930406318a153c497141107ee9e381fb26da32ba152c4db21f615ba14cc31124bd006600f801902090a5e152845b02ad0a3e23692f285171dac26c426ba2164434144424987fe055a123d1f70ae9090e3398f8c843f192401683732871087631592d882df05bc01641fb821a042c61641f382ae15348168a8683e3116418b815683ab0da466e846919bd060e0c18156839f0f640ab41bf81622d920d0c3bd07820dba05ec01d017906461a381bf0a85055e0c88157151106460d3851a82af146c0c8825902ad06460e7819082af06840ea8157263e28aa0abc1d502ad07760c0850483ab49ec0e7851b03aa06944b541d5905e146a0e7c1a1071e21620d0c969034a146a0cfc1a11f2e067c7cd41a183421b5c3718f9083433e6436c8f84833f1b747c7419587363e9c40d93bf0dfa53d40ad86b111da20aa0c8c1911516131c0d283771f7625aa0c8c1a7098d06362aa950082ef161c30b416793ae24a20abcb5d1451053e8da94ec82871174597413f92fe4e844af40cd87f64234066413587ee549c1fa411f9f6e17a401084f908be0fda041c3a3010504560d182f9074604fc3388b11026a04540fc81ef03f6052c14d8333024219c408f8679099e2c4c265828f06aa094c46b932502ae40b40c185430d5a386a08fc11f203a4ed209fc1a305f20ccc0d182c7071a04ee0008ea0826b133c0d1805f09420be208ac4cf0346017c1d1811504963f8c1b284a1051219c4337815d023e366c2a34115827604d408a413b834607cc17c411587460454144828b023e19bc6cd8542822b068c265811506660be208ac25106c6068c0b3888b22762fe400981150336150c0ae8e5b03aa212a08ac36302ce094c12883550746052c9e1938b0dfe517c35081b5022904d633887ea822b184c3028fe30ca219f2084d09d179103364dd83a6817b150c1958346801701c406687110a2602f412581a3073a14ec1c0911103f6002c0dd8109036e0b0c41386532679002e0fd824b073a0e04005813f019e045205ec1a3066e02f408cc76b0d0d02f62749323023215d419581350a86019e03386870ed6144a033c381049601c45ce8067021202f209ac711019904660d18054819b0e0443e8070812b05ac36082a3219212ba03fc37b06ee15da03dc1070aa101c6038902300e201ec2f8810706820e4c03f8055068e0dec58e8297063e0bcc2da859309b602544668bff0ab2144c05f86b7019a3f1c5ba818d1d3e198c09e80410275033640f878b0e0102560838055068e0c7c34380eb264501fe2f8839300e21c1c35b86fd104a1d9403f92a10d0d01fe1cf801d27b60d1a03dc071020e015403890230a8617c41928107068e0a5c03d85130d6e025412b838100fe092c27881950b6a0334125839f070222ac08c81350f063fac6128cd927a6242209ad18116e2011c9e781df0b5601045d4836f024a04d4153850728290466455824b073e0e045b78b57001638bca0a909a819b092c1cf8381037a09ac5b7800b03ba50545a9817726a2045c08c836f173e483203fc347012a0dec81185f100f6144c35b83950dde0a5c2a1868f0d0e1a5c5b5871d0f161e3c121824704923f1c3c2877b00fe06f40058b750cc501fe1bd8297064a507c15b821f043a1a7430d807f028502562f8834700f6144c35b83950dde0a5c2a1855906f2025434382450e3902561a3807b0a26408c2f8839f068e4e042ac407b8be2408c2a1832500f6156404a81a10b2502561d087110b162ffc91987090d0e194c358809480f70e8438885430be2041c14c81010d0e418c9a640718be214ec34a82c70712) (ReplayFast.packedGroup 6 0x6046bb44299c4a0e5437187db1c4e41b4212c37b0bf21092213ce250bd23fe427383950fb641b41bd85f50bf2389c212c66d1c55108e02d83fd1c4a38bc28690e50f721ef437086d90fbe1cec70e8e2d072a139c21186911055108e08380850d5200ac1658d7688430ff403e83d708ae105c229441fa1aa383a20ec2491055106e80982368833127471544178cf238c20cac1950f3508ae38a809e845308a411581f0882b042c0878c368827030c63b4411849235521ffc69b07fe151a200c15f0efe20021ffc69b0a6d0f861a9900687bf244c088899487b71a647d8819887b3062c0c485bc879b010c09a43458aaa2e4c8f186d28223030407684b102221cf439f8fa71f8e0d12174c91705d224921e0c57f24e50ef66788cf90a1e32f21ddccf70a2232ea1d8c043011a0fd21d7c3af07623cbc15f8f6a87630bbc15b8f36875f3d5c79380c31e9902362bf808c874f3cf40618f80874b0f34a3682ef0b2d03162c380c524050e867548eb1057e3b1a1cfcea705ea3a8a1cdc4110c3d0e56208854887271044260438988220f821c0c41107bd0dee208840082af10bc0ab43758862055a1b7c42d02ad0dae25d815686cb12d40ab434f895a055a1a0c54502ad0cf62158156864310a40ab431b87b6055a187c43502ad0c1e29f8156860710940ab42fb8846055a17ac42102ad0bce20f815685e310740ab42ef8836055a167c41902ad0b3620b8156857f10540ab42b78826055a153c43902ad0a7621b8156850f10cc0ab40f38c3a055a05dd37901e5019e38880ba804b019c0124285910a0a9a135d02504d507461c181d085070dac19e427f871e0afa132c4bf03c103e68de80f884c700bc3554223a4861afa0aec3ab02b907861be895e81130d6404441bd8bbe1aba092c39b076104161b983ba81c31c3c39a40d5a18e53e414b40cd8bbe3132062c57f0b0e23b426d8fb10c221404813800d023d030e2138156816b432426d8c288163136c5f490c902ca1252057c2fb0a1e14346ee40678a9637ec28a8f828053375417d85111d6d00966f88f530a223d7a00fc04f0bda01e430a9013114a10f403380af1ffe007c09580b107f600a40a48024805302bc7ff90690bda013c05883fb0c2a007c0148079207e0c9a058c005009e2fcc809843d00ce1854452801f025601e43f180d501a61224834867f0162138c80140b1890e4314a3d401f8c2a17b402787e317e60014809843d003e02c433f807900ce14ec40882b7015e3ffc06183fb016a18cc00d900308ca225436080b30d42497418181e0816b02d42b740c39022400c061801b08be2f1c0098255018a035a061c8950d821a3492e8461175502c630a85ed0186007c29d82b7009e2044809843d0b4202bc05840c38186007c29d82b70bda013c408800517e6019c01482230c2a229403c87e308be49e480184e321d214845be818705a60c72061c01f0a760adc2f6804f10222fcc809843d0b4202bc30a807907f602c493c80b589b6400a058c70f0cc902be033801f000a013c809843d0bda185445280af019a02c431880b50a76204415b86690b4102d62f6812b04ce1942058c5ed009e0014809843d003e019c05780cd07f600a41118615114a02c40958b7104ce070c05a843d0c2a229409583fb03de0c3c94040b5887a04ac5f9847d01c22c441a880b5215613e416c40b58a4e4a02058c005009e404c21e801f00ce02bc06680b104ce037a058c01f0bda013c0029013087a019c05780cd07f600a40f782230c2a229403c81e3020a094405a86332006006c05880c3211902c612891ef009e17b429d83fb016205cc47686b11292255c178895e8163061c0ad89490162257a082c01f0a760adc2f6804f102200145f99013087a019c05780cd07f601e400984df01ff49442b740cd8c2a229403c848908f212140958d4b0a7603fc00940b185de255a057c0b1000a17b402787e317e6404c0148223003e02bc1428281087a18544528079020a0b340c38125019a148480141258a76068c342865f0e2904161428281005207bc033801f000a013c5f980790bda0784131836f024a033429d8025282e21e2066cbf310220adc0d28487228a15ba058c0050bda013c3f18bf3202600a4111801f00ce07bc05782850502194c21e8615114a01e40f181bd025614ec40882b7034e20bc43c900309c215bc082815b02e602c420783fb019a531c34c90b5129225844548958820b138400281870a5e0b34358869306de0dc4082894b128222844a1410592ae0bc43cb89608163013c80983e50bda1f8c03380af050a0a0403c9093002621e4207941709ca0b3c35440af887a19fa033c04f202610f43f180af050e19fc30a910d00ce46e42428029015e09fc141801f000a013c5f982230bda185445282c1020a1574058829d03c2099460b429d853a0b3491e4105890a11e4002856f09c2191c83482cd030d03fe80182b7178d02be002804f17e6404c17a8067237203fc2f687e305e604144d480af0c9a00a4002804f17e6404c8dc847921d23ffc21e82230fc641a418391a7074a185410f8c21056e1c5217ac615221903fe00285ed009e1f8c5f9901300ce46e41798105087a18548868fff0c2a01e407f81a19b3a488c248852f08be2e32082cfff087a185403c8581090a44345c986c70d820c1400d81050c72)) (q (ReplayFast.packedGroup 6 0x83421c805b80b63a9c75d833d18d510e609e816b068909760e48ed10dd23b5a09ec055117205ac19981a305361c5422190130c521ff41a8843d030e04f40aa825d0b0a10e464484cb061e3cc2221c16b0e610b8e2a9855505c510f6a76814f0b0640b221cc7151e7110de2a0876b0a9d074e5d781d287670b3c63e43018b7e073c2c842e3860214aa0aec2c700020e341bb83b305c61e6a000c2c7000210dc16390230a762c540ae83330cbe0ddc74d849d1f5910de811853b162a0b1c0ae8333022a3a4c000c38d000110d62ac86b3058d0d269ea942d0ea60d2497f442f8492129a084c3330942000408443039d563ae41678c70841f07c42cf820f085e0bec1818f848867326c1678f50886302fc42f442f99223d841538f58885731ac1678ea687430bec15f8c64873f0e841cf82cd06de3aba213c35121ed0cae21284d280f706a429d84250016007406f807b19a2109c005853b00f6037c2a18cdb06564fe2213c4b10b19109621284cd0016133c29d84c500f6037c25580ed11e6109c28944298c5e1fea213c71119b5065e0db8196884b133c26681a8884313e4a17441f8afe22b47d84305860a355a20cc4551ada14442868dec882f0abc6d443c18132024c47f430ba022173a182cd4f0a1e346a168ccf105ea33ea165cc89057e3242135cca906de3222131cb6f06a2401a114c22904c635641778d5284c70a1c17a8d4e8453355c6a882f11ab9083e6508ca905ea32420dfc1bf19da0b3467941bf85ea0dbc67541b99f6252e45fb412d8372195c2ea412b84a2092c06c410f8afe136c90181bf0add00fe9b480a3042600f497d803e80b7016c18780c318c9016e63481571d49016602c8c6905f63ab202cc2ef061e319a017cc71061e3b12010cc3b025614ea003ce2504c6311c20b800704c6311c712805700b2016c6df8e0f1c42008470e8dd31c4e1b7420c402184c6311c02c8e0f00b6388430a80571b7e389437386e11c5a4054717400784c6311c1148e27000e109470f400787ae043c0038e310452389c0968263188e00840178e211056110c107925d172619cc245410f84d638c41148e2704c6311c0108e21087e110c70f8e2305961014017853b021e0434661908b1a4100be1148e2704c6311c0108e21087e387c0178e25000e38bc36c8e2d0dc238740968107010a1cdc3ef83950852139c4118d76859704b42d684690ce638a2135ce25000e38bc1148e27025a098c623826b09ce0e543ed87e120da1cec8728e21087e387c017820f010a23b4083882a84d708a47138e25000e38bc36c8e2d0bba1b8470e830b1c4210fc70f820f030236fc7128e2f0db238b4718812d16ae35dc214859d0b3206943ee882b0e8e4974882868d0a65083e71280071c5e1b8420f400784c6311c210820f0452389c0968263188e389421f8e1f005e1eac0038e2d0e6e1f7c1ca84e71681083e1148e270c0a098c6238e2516ae081c1658e1d0dce083c7168e0f0bba1a2c00d8427087e14248cf842b06120c1444c8c5d0d4a09ac46082d107810b2e1318c47084208a4713812d04c6311c712843f1c3e0b2c71690cb09d61ebc3ef8394859708a4713843f08562d042ee8605156a15fc8a0927305962302215c2291c4e17741318c47087e387c017812d1c4a3fe427383950fc21cec042810700aa2302114c2631c4a186437486dd1c3a38bc21382291c4a1ba470e8427025a10bc21e8e1f036610aa217ce250dc638b436e8e2f0dd238743458619025a098c62382970bfe17a46bb802b000e1cdc3ef839509ce1a92213c2630842311a20bc2a71c4e0c3c20b4229840e08a2212c43f084300847104419881e38ba185c2630042311a131c2630616113471384211c490c2e1318e250616111c212430b9c42098c2138451061617e4715866d1c610c2e13184271c42387c20c8e231c4a05e46df90170f721f7c185842989da0e5220cc41904c638942178e21088e10a2217d1651c49109e7128263089e10962108e2684c738941318e2105ea389c1778417882e388a211c5872069098e8998e250c0e184471386dd1c5d04b6131812c88431ba420cc1851c39098e712830704c6111c8b28e2084c738941318e2f229e1b8420f8dbe84c73894183812d188e0084710843f04c6387a096ce25060e389c36e812d1c5d08a67f8920c825b38941148dbf0a1e38843088e270a161b8c71886e91c5a455c70e902b223e38ac17083331c1e17cc0c2812d00c2483471481eb0b8e040c3ff839a861705fc6bb422982f208a462342639c4a055c2218e230c0a142c8868d21021a098c7148667083108a60108e2104524422010ce2500420bea114c021081e3882010ce250846008410384250a1e36fc8088e0f041e107a010ce25004236fc28784248043109c0b9805b1c4a35dc01580070452008471686e7083d08a66bb802b1c46108c1fe807d1c4a36fc0c387b51c1e126c11492a91a410086211807d17de108470f80210e66040c18593a70a16109220fc17b1c390c2e170830b083d109e2108e1f0892109a216c18d0da5109e7128e27084e1ba470e44279c4a1094287817b1b7d109621184211c3e016c03e8e25084e3874212844908531ba471344259c620ff471281f10bbe10943dc87df072a1b9c2738ff91c59109e718805b0842387c21184271c5a389421484ef0857) (q (ReplayFast.packedGroup 6 0x24c2043c4911b3a123c92e845f010e1b4a08ac195282103e629d81a7125a24bc22e84ab00020a1407c892b113a23441d18b0f03de09449d582890ca6039425491a281f314ec0d388a1125902fe00c832b2a52037c2128483094a3352033c1a7002901164b780c9126100560008019095614ec00585130ab203b405f88f280030114000882f00e1000600c8045105e0cac32f80010e2221f41aa801500cd0116212801901f220ac1248045119202dc0768101060e354207cc045093e02dc26480f926163e9c3cd811516ba0f5450d4115816e217407cc115144a045402284c9152241743b1872b0ebe1f040768115008a132421284ab08ba129c22e82650afa04441678470816f04540f08127008a162438780f90ca61c142ea870b0032132408a83870242046c3588425095603444ab905d06ee0d343af876312463f1c3958bd1025202dc4bb84a317ea0d4a094c0f508ba10ba093c0191279046e08a804509920064093811b1279049e49b90db147d046e1bb801917aa24ac08d905c8243256c49c894f20ba0ddc7d3879b06460eb207cc019008a0404264870f084a048424f88c91056049c07c8410824f12ac00c81431279048608a8019127a011425580190992050c4ad8939180e253a08dcfa70f364ae208ac1a7008903e607a8938808b006418b80190a7603b425585590d0e0e5c2184019808a068c26880190869011626880710236068c02284d10996109438a811502d603e433780830a860484180832d1d420ccc0be4121884a132c6ed8eaa81f3134407c81330a8503e60d184d1008a132c212812901f1046e094811b250a068c02284d1099610942a180f98e2a03e208dc1210746134426584250cde19e45889253051a404c0fc80cb0a8608ac08a85df02d608ba040c0f90a824e842a3404589a21312011c15d00e1006621284cb024e0114136902d0252006480980230306109430485e10c5901160948121098e109400c901300461344265866b0cee192c3228045058e4894040822320c615742a9835106ba0bf443d81d280e73c6c77a82cd1dfd0066094872f09a21a1c268800b00e603d4212804502ba196c00c85950492057c35c929f060e414428e401989a2002c022815d00460b1c397816300e6075c1ff838303ca03d426584250b160774a3b89650236006413441dd8242349a0ebc15d0cb60d0c630407389a2002c039815d008901ce268802306ee0e2c34d9296803300645c2824d136a11cc0394163804613442a1414184962dec14440f983e6404c6cd404589a2008c2658127024204a407c8141008a075c005816283af10dc0eb8383084a404c0ee8333053612b40fe822b940607ca0fec4250cf2060a0eec1d7084a07f48f2800d07ee060a022c12701f204a409084cb084a01120e9c3ff03a5011639790130089050607c84d10242002c0a0872f02c708ac3434045884a0f84131867500890506212901309a2002c011819b0e2a3a840bd834305fe14c417c40f98252049c26880230cd619c433780f90706075c8c9826f275e093c21b89971b3503e621284cb024e19ac136902d00460cbc809912f0c1a1cbc0068c4b0cc903de0cd827a804703e426884250046049c251866b2652002c07b84cb04da40b40948671065e404c39793af28521a7c24586f081f313442128023024e128c3359329001603dc265826d205a04a4337832f20261cbc11f93af2852077207bc2c70cae0be42c584db0b5e2f7a022d02d0305008e263802309a21094022871502520c0c09384a3024204a426384d1008a1c54265842501f240b41fb827302c6098c006817b067203dc4cf814084e7219c212902d0f860bdc12041d39dfe0ecc77a40f78242134439780f682c7026c19f8155229a19d45cc404589a20b1c2638023024e128c0b1833f02aa01120b1c2c705f2162c13992030d861af48538173298e065a07bc09f0d0d008e2638023084a404c26884cb099e03dc34381d302c613320e9c4252026101c16f81d30455133e2688070899b048411544c789a2002a011c129084a404c33c909f047e08ec01184cb205a314c33b84d1024e131c20385b30d4e134438a81dd058d131e1a98c53047e427c38a82c70b16136c38685af0a6a3102011c42520261344011868702420f0c04f41f7805a07dc53444c184923d4a25fc01d0d3e2352197c66f0252060a163c071098a130425f85b510560b1c26b832f0a721a7c3e98346898b1464260c0710756057225fc07111c2057225dc53b020203b469d44b58a7a38ea257d19f0f2512b681694ec815f3334749810b1a6100a60578028894316048954497892e3ba223fc47f1e5d125e63a81571e0110ce2198f30892b3aac75c82bf1da1122e65581571e890b2e165848a89270b9470242cb85960bec0ab8f288917328447782cf1eb112268459029092512162428f2b19020bec7904485890a055c1678f46890b322c15f8c92885710ac757447f992e055c7b5445b989a42ac22cc5a7087a005c813429d97fa0a7460444558b3e0a5a226c30728f9112622482b705e63222224cc91067a3ca2221c18b00250da62c3850915ea1b4a147c65d0add07561b4828f03a910f62d483ef08c910e621c857f035110e66ed820d841a3ce47b7833d194108361068f31061e3222106c0c302ae326a09ec13d0afe05ac2cd85810666) (ReplayFast.packedGroup 6 0x24f2017c00d004201140b58367030e0ce4017807f27ba132433a8b5304da0b2c03990130e3e0f6a03fc00d005e01d603a807f11de0dd47c2407f854e055c79f407584d63282039c48b1f1d00bea969497041e404c2dd81991f1e32ac1538f96804305ac0108073005e161c0e08177085a168436491e3034a160409e902708720034a2d8135052d00be039802120be01140d48075005e06140bf809b01ee06145a182db070642b4a46868480eb008482f8073008a136c03a831906660ce40c2818100fe0834281910705c643849c4808080eb136c022816b005e18a40bf8e3d240500be010802f1da101ce010905f008a22540b5839d066e069c005807309b6068c29d83c522a201d480987f50d92154c2af84ff0a061b6c626817f005a410402c87490ab501ce0398337073a068c02a869f22a231bc760901305e63ad2039c3370c52068c02a853b0d3e12fc75a82ef1d81016e16387148043016c0b580210a6201cc0f886730cda1b2441b8045112a052426d92032a06154c2af84ff0a0601342ef80cd0036065c4aa80d7017e034c06c405b82d60084298807303e219cc336883700be011444a817d0302066c3798083037e1c542c386d30b3a159431d8355026604dc109805a837f069c0d180550d3e12ea0cdc16b004214c403981f10d92053c316417d82d60084298807303e2061c19c9149029f177c02d40af861e0bbc0618c7e80e705ac0108045112a0614039809b012e024405795030da6058c271814f0025057e78582f11df1053e0798ce3029e057c1788f8106ca41f20afcef902bb3d5c3728f52829f0a1c17780c3017a050e3738f5c81e719b433980d70de502f677d81bd1dcd02be039809b0a760614010816b008a2254057810101da34d469982ef1a6d02be04181ef0cda06d411c85ed073d01ce03980f303460614005853b1f9e303c05e80ae81e701cc01088370e2901ce0c2807d02d6008402295030da606940b181a700e6078c03580a304260ebc0cc8ba325f203cc196822080e71aec03983af027341f40cc8ba3065a2cda039cfcf037a1ce40218229014648846ce94d901a20e8c3d8402182d600840c286288043404c0b5802106260cdc039815d0e2901ce0b5901300420c4c199833900e60a5c19b80450b0e069429788ed2302404c18983190e1e04e42d3860d07f20fcca2980491fb6367408f864d189e30ec49885630572244209cc8ed20260b7c813800d07f248842d4867f0b4a1992039c16b20260084189833921c2016a010d0130d92149428f82df204e01cc0104129a09a0fdc21e90aa8043023c14b86c700be00840d28129090e2d4a094c6c70042069c0d282970d6230ec941812906320ccc174918110c904a69418e5b02722b1a08fd07d033203b410540738a3e1b2481382df0a4a1b1c80980730043008405fc7150346002ca6c40738b3a017c022867300e60034a4b805a80ef0c3c0618c8680e705ac28188c3030203342ef9521090e0682022c16b008a017c03985870b3e01dc476814324061b0436491e3204e00349e88297023e023e04780bf18020a9c57240bf861e0a1c576408f853a2ba203bc04500e6167c03b858700be05ac354947105360ccc45c808f02fe44cc0af86d30a620d5c1c1856509c23fe488b8b41084216a45fd80df017e3f3c11480ed12de21dc1a08972817f3f44851408f8d520ccc02280730b3e05ac0c387e7017e0a5a03bc1a500e70114039808f0d5222e403b408f91f201de0d1871480e706a402a86a9066e0e740b580730c52404c45d817c80e705ac0948530808b01140398337035201cc19c81850666417c38b8cff00321a0c0e98c2115de07c489785ab05460e8c809807680e701cc022819b0d520a6ca38816b003206fc5bc831300ea023c809814f089210ca0dfcff91682178c342419b80aa1aa2039c04502d606fc8098531025205ac90185530a621b2436084db034601cc0aa86a3064e0d9c280801b11d200645774073a14a4f4403981830136066a0dfc04502d61aec18986c10d9206fc82f81290032074c14d83271a9238fc61041d3a7a2051c342412982d6480c2a986c109b6015485293d1025214020dfc16b06261b040228629030e05540bed3d1285208f46228542808b05ac2c3804502fa15fc0e090c924061b043649013204e005c0ca818702aa1a9c2d4952100be43a42648464832b136c2c3816b219215fc1998c4082fb05f419986a882fb01142c3816b030e1f9c05f8183052e404c2cd83130d92409c00b945b26b20d7c1b090e91ff216a47c68464817f17248098b41062501160b58587030a18a429685690ace159429886c90d82540c0d381a5068a16840bf905f1ff22d0421086a90b52178c14d92d509920e0c5c58fd11f9e011406f8073017e0db4196811c817f06fc68540459ad2011405f4163866606940bf8b4305b60d44a9587fc82bf0ccc14d814302d60d9c8b181a52a56517c18941438b0e0ccc0b58155240618a41b3413386660a6c0b5813306620d7c1b0814302be0554062415fa8be053c0bf859f00b5050e19991cc82671b04199829b02d604cc21293fd0c5602840aa84b303e2007ca1782d68267463c14d889b03ea004c0c583090d82161c199805f027a438c147825509b6147c379945f029e04a60bf8182824f1ad449241219236073c48e411b84da))))) (q (q (q (ReplayFast.packedGroup 6 0x7c414b81bf020e06c410284db03b6158418a86110d42170c27c4107852e17f404781f1037e48848da9481206619340f98479043e185411d94531876041c14842ab830a06fc33986670382075c37b820c808b11fc0228c9f067a3cda151c1bf290d0a76711841519890a5618893b2852344e4174428f809a40c2055c0df01561d6213cc1bf09f104f613c828f05de04f2147cee9057e3bda145c28b05de030c751428b9d5a0afc752427d84fa0a2c7b482f51e950a2e14382f11ea909f67bf8f5b05de3dc213dc61128e20c7213ccef91e020adc77542739d5e3aec15b8ea684e309c47958f2305e23cca138c2711e8e0b347b24271856e0c847a9413393562a54192802114d9002e099800a81a7034c00540838106002a04fc09f0015027604e800a80ab01540054115822a002a043c087001509be261800a84d71284005426586d2002a12cc49f00150956a81800a84a710b4005412d825a002a128c6d300150236046800a849f0ec4005424da2b2002a0dcc1b90015091e1ed800a848b107c00542438486002a062c0c5001508f68aa800a845f2fdc005422b912e002a070c0e1001506360c6800a844709c40054135826a002a110c6f5001505de0bb800a842b2f2c005420f91de002a105c8c900150816476800a83fb2c9c00541f98722002a0fac82f001507ce12c800a8383070400541ef9692002a0f4caf900150796461800a83bb54a400541db9f62002a0ebcf8d0015074e408800a837f161c00541b18afe002a0d2c1a5001506a6387800a834f162400541a38e26002a0cfc1a70015066e264800a832f168400541958b3e002a0c8c59d0015060e2cd800a82fb166400541638b02002a09ec0c31dcd01d6005859f00e904ee10381068273181c0d84125801615fc3a14119896e422a087c45703050426107800a8047002c2c3810e802b10ac01183a11d45001e00380151059008e21583a102ae319a00ac209042a3152005c015001614ec0d181e0802b00541d580230a2500561d586f90029041e14b90bd2419016602c8c6b05e63aba03dcc691d760a9c02c94f91d7901c68c086d1052d007611d8fff03e10066006914a802b002c29d837d0a260ddc00a83190e2a0b149d0849d00323b1200ac00b0a7600541be83470a2601c41bb876b065204943434015801614ec1be851300e20e3400a855904fa1a1c199871502750056005853b06fa144c038838d02120462005d023002a01c409c813d23a6041c09e800b003a01ec0ed80070322156209ec0710272041c1b2802116261074756413980e2041c08080ed00160074811839d02721c441e186870dde0e5c96e875f0ec61d943c28781104a091c09e8245286e0de46988279052a0ab415588cb1a76078c15e854111820a4209ec00b051504e60838ae28017002c81141379a760434760413389c61b4a094c93120a625ba069c42508a2147c2ce85870ade00140694083834e127c041816b062614c48cf8b7901ef1aa418e409f8b0e00840b586250c560c44339866d013e14c492e83130a5e467c27088990c9d027e3368673004205ac188862b0c4a1b045a0801b01ae027c369856509c618ec8c485bd06c60d741aa8253030e362ca2d81e8813f19cc33680d7084a18ac0d28405087e102c07e81870b3a052c7ce86d1043209b461d893120fa0cea04ec16b0042109404f8be1034e020c04e867e81a716742128451096617bc874817f01121aa204ec1a502d6008406983130d921b0401681b701be0272069c0990426115204ec16b0626445c36086c9036e00b40d392311072456c04e409f82d60c4c36486c10d76548424f8021084a034c04f829b0ffa4b541b086650c6e16740bf90e903e1034e2c384db0afe49e4332409f82d60c4ca9086a901a6127c01081a7084a300c04f40d38d92127c2c3851f0cca167493c409f82d6008438a808301a60c4c3649521013e161ca8186d30aaa15942b384e3026e061c2de80dd01df0f4c0cc806681bb1894339866d01ae0412069c587233e12bca8185310aaa15942b38ffd026e061a04fc083004205ac04f804b809638d204fd18102d600842128299240e4f740ef85a92145027601084250966027408088c30a1605fc09c809f017e338c683810b12de11ac24e8f42817f359c6a68d630366345a04fcef11e2e3c3c0d98d968107008431580a1047e008438a84250c56028422a81f1003f007c120407f9da23aac0ab8c7080ef12d425e84b880cf3b4c03f8ecc80b73dcc797836f1ed5011603b847e805f51b443b8a0680430084017804500b623e4033871480b7019c02d407f8dd23a72022c02f0b3e0082017c021003200bc0108045002a06a2022c021008a05ac476950311861b248098195204e548400b805508ea017c211405591863ec4138858700be04a2017d05f008a05ac02a8587005e06140b1817f0c5214c43588f8d00fd02067c78f6305ea3e5a03fc07d079a01cc7c78f63057e3d12039d07d01da0444102405580aa1a7c772402f804205ac017807f00e6083c1658213292d01fe0178021008a05ac19c807f041e409c364819e80ff1dbc29882cb0bbe4522039d01301de409a017c021008a05ac006802f0302516c21d8b4f0b3601cc03a820f2a5a404c41c407380be040414d94970596404c18995210d7620e48748e3f038e19bc06e809f2662) (ReplayFast.packedGroup 6 0x37c06c8bfb020d04fe00e80150c0e00b431680cb034a04e419f813f091e46bc16f818718760b4c4b780450dce21da09cc33f0835032e2058014805b053c0c2817f275900560df802d019600542d393ad02f602c412940ff8406156c3738334802b032c011801d037e00540d48197031a094c2ab852b02f62d042d78a8517410056065802d231e008c0df8139029a181448680e302f605e40b480ff002905360658023037e14c4295817b02f2138435282db236a005209cd18f003a06fc31080e306e605ec0bc816908a603fc29590fb0ad2063427084210cda006c542863a81ff06fc2918b4105b646e40839036819700b40df817304a614c430280b18352038a016c02302d60ccc04f8252804707040d48023005a02c40ed80cb03d20954302816b27ed032e0df8607087e00849fb80b48163008c01685df038219b40d484db037e06940bf817302a6432412a8611234210fc1df82df02722cac61d848701da0d9458f402d837e05dc0f2817302aa23048644023804605dc0bf82968047008c26d802d038206a406580b102f203fa065c1bf02f6432430893f706664292058c0230bd213f426d802d036206fc0c3816902ca14a40658005206e013c058818b011a15bc201846300361a8400f81de8197136c016802309fa061c29481690bd206c400e81bf0196022435080b1024a0fb42018b670036062c93c80d6824b06c4046808f001e22c2065c4db004613f40c381bf02d600b41208af5188a05a467f80cb07da409a065c4fd030e05ac0df81a50362248c2f486a707ba05a45b38d470dbe40a405680528047136c01681bf034a00740f281db03de088c0c0817f02e64324308802304de008402f808f20260b7c00f8487024a0156622892300a707ec02989068047076c0bf84db005a008c0658405011e0152011c1db02e6136c01681bf219218440a6817f0302088c0f781e50362069400b818b204e0fac1b9802321d2118c056801b012a30ec00f81250b9e06da083c16303163f4a077c1bf02f2102c29640bf837e478c56b402d84a205e40f8401d805a05e400e86730816094a029c31f065229c200ec107005a05fc077817700fa00740d2816f08a206e40d480530c92178c2f382db017e020c358807300cd02fe020831c80a706a40c880a1013218f4029817f02ee0dcc0e986a9240e02fc00d8633058502fe0bf81770d52024c050817900fa06940df850b09c22ecc04a8ad70ade16f44ed86b108c240a41e98073124603b405f41d38352028404c817f02ee06fc10284e115ae1b040e9420582ee3014352837e83a7445c36682db0d262ca4a2f41b9805a05fc077801d0a1609720bbc4db049905be0168179037e05bc568819682df041c0168179037e00840d4913301c5041e0168179003a06fc08390c902ee14c4339827a80b7016c1d3828706423cda083c0ef24c200b40bc801d0c22181412a813d04e251c437383ae81df00b40bc817f003a18f40df80430bca074c0cb867300a603fc91b83fb244241c43268479014214c458d821f222e184c16d80ee81ff09544358204805b00740df802d020e05bc0f8808f037206c426d805f16d203fc40641b9a9024884109805f058105be0df86730382075c5f14107805a179400e81a5037e041c339843f048618ac0e0818d04a214ac91b91b907f605a40b5830b28a6001c61d8922820f00b42f2801d034a18f40df81f1276610141b981070322014c0b780ff07f6136c2b790290c6611f461d801b003e06e40c3852f02aa1b041858071036d06e626d81a5037e05cc0b5840f03722bd4846919b036d007e00f823e836f311449140ff837e003c109852101fd041e01685e5003a067c0d281bf0382065c0c681d7051e48dc8dc83fb030e514c0ad816b04820994622810703f6248a083c18d03e209041328c45037e075c1fe8107028f2bf44df410784ca3114083413f892e04fc19e8412827f31cc1878eea805b06fc14b867303ae0694016941b16aa2f6208fc6a917460112016c2970ce600b4315820c805b06940df82970ce6075c4b786670bb600740cf820d0c42114c01681b70c8a2cc409d8509023e1f94148413b82d61b040bb411f8a121f94083c9150646245a016c0df170100760cf81a5037e06140c0817b020e0a5400e86730bb618ac0fe822b02ee094c7fc90e1023e06dc06f802d01be506a08fc177037e08ac44a88290d260d0c1c182dd04ce506c016cb8112dd00760c2817b020e0a540df829703e217942028373003a0fa40168d4702dd00760c2817b020e0a5414b85e506e607c40c08319033e06940df801d067e0ccc284811f01be20a432888690c6610840ed83fb28a604ec5778c3b03520a4208fc1bf036e0e0c27082a3053e14bc9fb81db077100760c282970bca041c0bd829503020c640cf81a5037e047c19c8147036e1384151852f048a48dc8dc83fb003a514c5b7826318760dc4329813e828f0a5c2f281f1037e20a432885b7028e18d40ed83fb28a60aac0d4870b070e0a4c076928e85570e1441480df037e1b342978c15070e30ec149c96f1262411c4af411f830a05ec0838295052e17941b981f10302067c0d281bf0686460404a8259036e16dc00d814701be0e1431a81db10d20b241fd9453052630ec08f897f027615cc76f410782f606040c28319033e069401082ab011e)) (q (ReplayFast.packedGroup 6 0xec11e802f0232032c0558863014e03da01dc0ad08c200ba002c18b02ee0014056803a800b00148748ed480e7094c22386848077005c00781bf0aae40a492e86370166065c38186650512109c1ad835328be0762001c02702fe05dc02d8179030a067c0d2807d00d6377c010816d07b216f4001916d100e183c06c801d0242111c32c81f50d0a020c35886c10036034c2b580ad08c221dc4b78ebb005e089401d80732382281c07c8cd28077340401d8d62805f09b401741218042094c336845081b3016c0bc8ddf084a0082001c17f02f2016c6ef816d004216f405283d905c2030c01381850a16000c6d78f0d1bfe00e40978121088a14c47aa861300c60362090c50b003a3da47c385d108d20e043d4874b02c2018c0908f54800705e402d8ddf00060084222801d0243111c33f40f996be0472001c17900b6377c0bf816d004216f41ec82e10186009c0bb8185034a142c29882510d62184c36084d51bb2000c77c8d9300c617e406ec12f0013430c1bd4003814a000c0318eae80070b8406c8d9f0bf20dec3db87b91fe61da485b81610012000c09880dd1af2176486b838908ce15e407c8db109e61a943e885e30d1210a46d640f99af21a6415882db038a095c06f8167196903764598451032a36ca06cc039025e05843a690b70e8e1c643dc88310b4606b41bd8e41044a3d5a061c0271d4d029e0bc803d00da05fc28f81ff034a016c051860d037e065c87492790e0602b423b866513820f041ad82888137084450e403b8956042c00e848f10ee25ba013c05b02f206140bf81a50a16026c01d80210a12030c06c8d8f1bc2398401382ed23c63bca013c06118f238cc0d6812f00da028c01e8cdd004e43443a687510e321ddc0538d3f2632474413a8eef0bf607b206cc19f02fe016c0bb803b0042142c1a080dc81773e9c05d40c3834a026c036805b0076028c01e80210a1231e40bc817f06de036407c80c3032a36ec01d817f00b6008406c8177033e142c27680dd82660cb419189a081870dbc061802102ee00742478e2301ba369a07cc40b0135037606184ed055e037466483e31cf503761048121137a268406082e51979036604d840b00760dbc061817f030a142c10a80dc807700ec0c2809b088e05fc28581c88077026c01d86e9088e3aa201dc09b02fe05dc374803a8197036406f80ad047900ee285817900b6111c04c8445003a032c1ec817f1666369c6da84690ba21b9c6db80f91af6435c01d87b30e4a1b846dd8db9032243a435482a9231e07142de825b015a32da07cc17f0a1605e402d84470132111400e80cb0dce36dc2f586e70dc236dc7fc8db8819713b40d98039072a1f747f98747071217142ec85d11c0e03e4725409b8136032c212845081f3441415481de81bb3c6c6cc81b31de9032e0bc800b013616f412885690aca155429881bf0c0a113c06e8196813705e4010809b04a215540df85310162065c302800101c502c62988605037e02c204dc09b032a02fe05f8287019502fe05f82ef01863c9205fc1391e59026e0bc82510aaa06fc0cb816f036e0dbc7b04097801e005c051405b80b602840108091012e05e40df81f30336053c04d83f90b4e409c071409b803a016c0508179037e2fec05f852c810303b44a3405b80b6065405080210122025c0bc81bf0102189c31186750cde409c00580e30026035c598408182fe028404b813502ee026c354805b032a00840bc8185034a01f418e86b10ac203e4040800100e503e60c180a10122025c07c814d088643a20a6c565017d03e627180be8137016c0ca817f0142025c09a817702f2061404d80f9029a054c77a820f0dd23cfa0a9c19502a611bc0b28b99124d06de16682bf1f0905be794820f05ea3cfa0a9cf931e820dbc7c540f98136016c0ca817f0142025c010809102f206140d2867502a6037c0b280c1019203e20b2cd0519d21ba4685409b812e016c0ca817f014200840c2819f0135054e3258261038e0e0c1a592e305aa070c4cf409b826a05dc04d414d84660b6c5a083c881372a440a98f13064629e202dc17f0142025c09a81770136053402d815386822afa02dc0a1013605fc04b813502ee053400e8021012205e40c2819f00b600b45f6827080b71aa402d8ba302a60a8455f4153865232e202dc05b1e1e36c47008233045a392474282af05ca28f204dc01d02fe028404b813502ee06140cf81a512de026c0a9887701be2e64354907d1e6e11a47c4415392de05dc01080c302a61aa483e81651de1054e00e802d1732037c0a9409b82fe05dc0508021030a067c0d2809b1dd23cac0b2c34112a20c8c4ae415381860a1c79d846d19dd053e0cf80228137053405081cf013625ca0a6c0a108ce1ce404d8097040e00741b5814d046608d40dd8e23035a3a9418d814f04ae218c136881d282a500c08b80ad01561d9c052815902a6350c6c88179078e378a0a9cebb0dc21b9c3548f791eee0ebc0c890e8829f028404d846706d6037c1e7414d8142024409f84670e720dac0a6912f0195053605084670e720dac09f80911eca3cb415f912f1e9104fe00e867e82730afc7a440cb84e20bd41b78f20805b00543038023005a21d4a4b402d81960054303802d0c5a008400e8139174e44541258ffe8273069406580150c0e00b431683bf003a06fc09c81cd027e) (ReplayFast.packedGroup 6 0x5fc2858039017a39a46ca8de711e2377c09780631c6e0b8401dd0d1035a00dc569403982f2069402d8003005e09442708255030a00e4a1786e31df900e60bc81a500b6000c01780350896094c00e800b0b7a001412884e10aaa14c412a818502fe142c2fa80391bbe0b8401d8c2b0dc63c1c6f48d97202e018c8a3403b87ce1a943718e9c807317d4225850b1b9235f47328063202e1b8c3dc8e6b216e30ac04390d101520b8485088f6806b00140018179034a016c0178255037a06140108ddf1cce398c17a8e68800b05e40d2805b000600bc12a81bd030a001401a803b00720bbc17a82151e3500e601d80350c02019400281af02f2069402d8003005e09442aa8255037a002c298818502fe142c22585bd06f600743db87b90fbe0e5403080391bcd0186285860100ca0dec3dd88030896078c0de86e300c230ac53b91b900ee17141cd406187ce09ac0548ff919c6126c6734039814a06f46ca812f09de1c6478b80371856021c01c8e36807700d43008065000a05e40d2805b000600bc12a81bd02fe142c01d837b0f7242dc37386e900c20b948688d8880c300bc12a81bd0a62009c704403b806a00140018179034a016c0178255037a010c0c2817f0a16008417a92ed236a3edc16d803b1ae6371470482af0412546a01dc2db03c60b9401d820900ee0acc6bd403b85ca287448a80ed1a2900d6002800302f2069402d802f04aa06f4021818502fe142c01a803b00424bb48da8fb705b601840368da11c863d7410485d680db0b9410890bb122a03b468840619ade37c46e08df30422547201dc035000a000c0bc81a500b600bc12a81bd001605fc22585bd003a00ec3748df08077029422581af04a2155412a81bd0a16018417286e91b4204bc868874d0dce1c647ae80371856021c7218039819e42f201ac00502f2069402d8003005e14c412a83d7030a02f43718efd004f17a47fc4005834a016c001802f02f206140bf8005004e3be2017c04300da11040514027808606fc28580270146036c03681bd1f6e0572013c4410f9e37bc2e68d9e800b000c021805b02f206140bf850b07fa01943008255037a00146f28dfb0422009c225837b003a1eec6fe88030b8e0e6a013cde507fa09540cf8021236a3edc15a82db120d0016001817907fa09540de860100ca078c021805b02fe0694285800505ca009c1bd802125da46d40178a1d01360824722402f94322db4689402785ca078c3dc87bd216e1de40b081eb025e2862002c1851d29000e0bc8185004e030c0028195005e00ec01c8003059a381417282eb1e15000e01c818502f2009c001802f0076020c002807305ca2d1c5a280351bdd01ce01c818502f2009c001802f0076020c0028bbf177a00d477c4039807600bc00281950186009c0bc818502fe142c222800b0b7a029401c8def05ca3be201cc1af00ca18041bd87b70926364c6f28039025e1c6201dc005032a000c0138e86806b060c01a402f800a065400180271d0e00140ca802702f200bc7024035829a43a2017c1af000a065400180c3004e05fc02d8185034a142c0308035004236cc097802f02c21d443bb803b1f9e03c46a290eb1ab900ee03e819b0cde3f3c1468ecb126a044450d403580c206bc00280c3004e05e40c2817f0a161114227800b0b7a02940178d931b3e36ac300837b102e43aa017c03916c1001600180c3004e05e40c2817f034a142c00e800500e600bc7b38e771b4a37d45e0803b0ba201848d48877015500be0398099000a007400180c3004e05e40bf819f034a142c04b80a7005e36bc6ff8f8700c2174423480aa805f06940cf817f02f2009c0618003003a00140398099012e029c0c285fb005e35c46f28dfd007217442348499093a0e046f78d1d0f52102c08081031bf609d410881e6805f06940cf817f004e030c001801d000a01cc04c8097014e00bc03085fb035e119c43b8469022e500c6d68d5f014a00e409782770e321dcc0f6402f8a1606940cf817f004e030c001801d000a01cc04c8097014e17ec049805b030a127401a816317f61224077802e806b018401a81171a26357c2e880aa806b00d42e285d90ba2172c6af8e471efa04049ee919323a900d603080ab196a344c01a8101070209d43b840ab807204bc8788380814f36047408e830072174423483810f5a20143e586410726095c065848f01f2332a04bc073000a007400180c3004e05fc04b8d811d023a0c01c85d108d218bc1c087ad100a18fa04bc005004e05e40c280971e1a0b946ff4097830a05e4013800301060b8403983d90126001400e80c302fe05dc0d2849d012e40a407e80d7014e102c0588252814f0a6400e81bf0cf606440698104812f2364205802e81073c4417282e71c0501ce00280030186009c0bf805b02f206140d2850b1f9e00ec19082b700e612747bf840b1ea901ce6ae840b1aa100ee73b8f691b4a37d45e08d5700c217ec09782770eea0582002c005003a000c061802702fe05e40c281a500e63ebc01d802e80e7102c3368252807700740138179034a06fc072803b007a500c0658163047a2fec431856d24ba029c296403b891e21dc4b78ebb0216334a017cd2b1a8a344c6ab8d5f1aba00e423485f704221702002c179034a016c04b82990316003c00e8003004e05fc0bb818500e606443368451000a))) (q (q (ReplayFast.packedGroup 6 0x240b8800703521f92003c425001618ac001801508a610140048171004e069400e802b0fca19b4003828d27ba462c848919280571094005862b000600542298405001205c401386210c4a069400e819f07521f9433680071c224f748c5918f0706004c4da92a51a1d00262128003002a114c202819f0016008c31586210c4a007404f809b0276155c00482010fca002c31584250006188400e819f0046027c09d86250136155c00481a5020209645ec8ac6804f1094001801508a610140cf800b004618ac3108625034a00740df800f28a6009c71a804b04320544354802b012a027c04d85570012080400381991ad639447068d0d1ef232ac7a2805d006500ae315842502e2001c029802a804f06942128003002a514c229840507fa067c00580230c56189400e815b02d605cc0b88027009a011c003404d809a25bc0ea804f865a0c944a6404d83f60cb457e8a6a804f009c0238147005725bc48a891706460752013d45300a2037c01386a9217e0742013c2db048e248c09b8c6e802b002c310862506e610940cf80230c56000c0d2801d087e0fec8dc8015001a012402682130d5205ac0b88027001e514c00386a9048e00ac49181fb053a36f4483402b837e06a40c8892303760672013c62b0c42189421281bf0a5643ec2708009000e040407f89228017000c0d28425003a06fc0f882970016061c0b585210a52009c02a802b07da013c1208af5188a013c024800f063a1aa485f86a503a20b542dc808506ae1194346819102c9015621281f10a520a5c2f4831c805710940cf802307f5009e212800303e214849d98297037e0fa41f38b6706e6041a005c425000607c414b81bf001615942b3856909c2147c210831c8017000c2128297009a05cc0f884052766069400e81bf033e002c0b183e706e6041c00980fd0296062424381a1003e01c40b88054801705cc0df852f0006109414b819f0046009c02681f1080a4ecc0d2801d23720fec2d4894500ae096400580af0cca0a043fb898f0056022c06f94150eb20562045c003084a0a5c8dc81a5003a09b404e402b884a0074342819100060a5c0cf80232372009c0f881a50436022c9a990e908ee30ec4b7846d005502be212813e813b00ac042c36d121d002e12c801d0016027441f4057884a007402081a90d0900ae66b80af084a33840c281f11a0e067c67e8b0d161630d467d86d91a1634240d481a5032205ec0c08cc1196e015c277802b0162142c8748405072a40a43f08cb10e76043404240b18d9e0ccc83e8ba3021a0b12057c6e319a502b61f888a1023902ae367860b0d960e8c9d740a98d9e182c36586930619029e26e868b045d0016002950c814b02940538c0902ae2f5a053c2a706ea2f4a052caed15d20dbc56f409b837e065a04cd12b017230ea04bc12712ed024e13685971261021e2f48b3907ee003c00688db132609e2041c61123f2020c813800d0269020e22d904c810302047ba82a719310206143830f194d018e0318cf880f7057c780405980b201ea03bc0771ede32841798f5880ef01dc18782fb1ea101de64882ef193501ce0d88163237901b680991330475019680981408033006433980648033065403680190006431a00cc019052d01b60ca801d29f101960ca805b179a0422031ccf305e233f200cc06300321c82031c06311b6017c26d81bf0362023c2b7845907ee3134006812480c7376c1f9873907ea169c43a81f080c30d941a7896e80b702fc138403b851609ca01cc179005100de0b1848f091a19cc2af8196806b12140578485006a320c15b8c8c806b1214179833d1e45002e1d1888b0ffa0562004c01b036a064a002c1cb082d000e0d2817900b6000c017825504a21384004800b000a00d43e786e5285e3d5a01ac05b000605e40d2802f04aa002c004825109c206f4a1786e9028500160058009000a000c0bc81a500b600bc12a81bd008605fc01091b51f6e377c7098e731b9639bc7388d7f042e175a005c009000a000c0bc81a500b600bc12a81bd008606140bf80610076002c97691b51f6e0b6c01a82f51a5a385c74582af09de020201acdcd1cfe34ac70a812f035a00dc1579065042e1db407389128017142c0bf81790006069402d802f04aa06f4002800900c200ec01c825109c2002c298819f089616f400e8253014a01947408dcd1cfe171c03185f5006a0dec3dd8803064a0e6a032c6e91cf2373c03285f9212e3a22032c12f00c600d480b87b70f721f7c1ca8323064a216c0a28718807736043748d8280730184004800502f2069402d8003005e0944270855504aa06f40058531030a05fc28582e100421aec364844b0b7a0074052806522c650cc01c803b1b0635d46c28217033101962f690bd2372033c0d0403b8d760b848b194330dd200ea030c00902f2069402d8003005e094427085690a6209540de800b008605fc28588f100d6377c051801305c20294a1780390dd2142c01d86e71b6d00ee01d86e71c9900ee01d86e71c1100e601c8dfb1b56391401dc063025e00ea01cc0390dca36c201cc5f5006a1b94700403580c60372004c005000605e40d2805b005e09540de818502fe142c01a80391cce364c6f28ef91e16377c09780630bea0b84004403982f2069402d8003005e002c01a85bd014a0014128856904aa06f429883d7030a) (ReplayFast.packedGroup 6 0x5c0088005034a001c11b8023074a09b400e80c1140e058c04c4023802e00863398076803b06941d2811a802f002400081a5105641e40de81f302f205fc0098028802300240028007002e007411990f50021007603182d105de0a1c67a4017802e007467882fb1861007618782ef185d005e67c8cf305e630ca008c009000a00040d2882b000e08dc11c9079037a07cc0bc817f077a004c0088aeb19e5004617783ba8013000406a803a800b000400480d5000a0694003800900b600dc0304009800a06940308009000a00040d281f30022010c97680a300d201ac00b8229003a05fc010831306ca009a010c72707f2029c365860b093a09f200ec1a50086028c035882b003a0c1c260401d85e20a1c73782111df1005e00881a50086028c0348009000220ac4748028802300240008058801300040d2802f23f2438418e87e70226061a002c005001200048fc90e11e1100260028001034a20ac003800903e6004484386050c12180c20c817900ee19cc1358fcd018e0a3400b4011800e00040d2882b000a00240f981f1008605e40bf92ed01461064182806b0d9e1c9c35d952107f2371c0b181a502fa017c0088b69062a1e848c980d0802313d46714009800200240f8804302f205fc1fb8419049e1c9c0d4818c80130694000914b210e003c00682130c0a1824301801101c20e6407d8017018d001600081a51056001c06a805b006a04f401b807d02f205fc20c86050c5a17842ee93ad1c4614141d7800507be0cb45d14007801200f400081a5000e007402d817f030a008406f8b5307ee093c05185ab0bd2063440c911b063900860d28001000e00744158307004230245fe82f117d500860048007007a007402d80730bfa00840d28001235211ec012809129b207cc0c28179004604ac01f86850cfe174c0be80ab09f20c72011c009030a007400381a50002016c2fe882b060e00f401091a908f6009403581f302f208a432a86b500be00ac0be848709f213746718023063900ae33d8f91015602a2012c05b03e606940d580a3030a05fc0d28001105600ac0c2817f02f208a402d81a500020c1c03d802d220240ec012402d8b6626ec67f865501121ad4210817d0cf6182c7c8402b845e063426e8ce3063a0c1c011d11b11b100860008007003a016c004803d1f6e0fe48de85ab0b4e07cc365818506390076004803d003a525c003803a803b002401e81a5003a2d4ca019079014605fc126818d09ba03ca00ec009000207cc00e817f002500760048179000e069400080291055005e0d28655060e53ea009c0a7132100260008059000f000400381a51205001e0008007034a2d4c20440078c9a000489f94f90cfd000e04b82e8800306fc0038021002e00040b1819b03e6075c0d1800300be008c8da802b003a2394024847b019e525c1fc8bc70212169c009807900da0104004947d189e1b640404009834a002200ec02b002e001c000819b037e075c0d18023236a0074136402b802e001c000819b037e075c0d180230006058c00e81f3005644ac6ce802d001a00cc0bd80450e4209ec8134045800e069400081630336007400b81bf0006075c0d18023005607cc8958d9d005a514c8da8c3b074a24c2019c1bf079500b601081bf07f22d9c020852e8057069402494d9292e0fe48ca81088003005c003802b000e00840d2804b008a067c019800100be00b405682848003012c00081c08067012c0e0803303ea02da019c04b000e017c02281a5126225bc064802d800e0694025804501be070426d8017004206fc0ee802d0066432405a817b02c9012e0d181950045011e33f91d1187501160d884db002e001c8168021034a06fc1418045045e08840b985a70a5a43242b0902701062d4c1ab8268808b06fc26d81b10506070481687e70bd202343e1800f04d20d5c1ac8b51010e0a940ce80c480671f9c046800f03624fdc2d886110c0a119427c8b07160a0bd4585402d89b606c400b8007045e4774066867c80570fcc2d383f5001a409c00380171bb61ce40844017800e00ac0018075002d00ae0018007002e19e403f4017802e001c01081a5003a00cc00180350e4246bc30382df033e00b408f86a928b601140c3907d06320d0c118855b18760d04a6c802b17720192019c003052d005e0bb81550362136c27f8007037e005c46080b4802f005c0bb825502ea043a00bc17702aa06c426d84ff19fe001c01081bf2266409c0528297002e05a45f4819b0ac2429c46290e8802b25cc49182bb1291002e0888a90800f001c0bd8425033e008c0018295003a002c019801515320c64551834901da4d24526833314e100ce003800b06322cda015c38d253628c2005c00b084a001c0bd801d00060a5400ac2a30352109434286810c4a1202005c19f084a001c01181a500160ccc4bf895f12e621b44a4400b834a067c0f0838d06ee25fc9878956800f069421281bf033e002c310862b0046001c0f981d7013e0054004804f03c225fc16280f5076a22dc49e4015834a00240018015065a06fc101825f236601bc20280e2802b2a8c076934914e10026013800913624d0c4ce400990a602ec3cd4007833e002c3158003034a002400389bf002a009c42e89ae804f245448b88a1124900563158425035207d40808bd91245001e212800b0c56000c00a8453080a)) (q (ReplayFast.packedGroup 4 0xe0cf8001034a001418c818502f6002420694f9052e001c20491f90416101c89f88db001a19ec3269221003607e467f92810006069441583651bd5000e2dd8002800f00140c28001000e067c00494f9052e0c640d480110026006400d840d002d006e45a90bc802f0694415823b002d0066a7c864d227e19fa00bc44d0005004e1b28001000e06940028185001253e4008817d0322023c14b817b1056011c75d85e508f2190c1db8517010100460d2882b00320a5c81681a5008e09b4498830728d900260028001030a0162002c19f000a0024008800129f2431c00f4011802600440f88001034a00e44154013801200440f88043002607cc000872707f2004c002801103e2024400381f300021b3c0a483d10c9a190c004847900860fbc0b181ab034a017c00b952b28ae055414d80a70036182c341801d05b205e435d401d82fa13e200bc013000a00440f98001002e4cb488086130471005e0098005002207c4048800703e60004367814907a219340fb817f014d004e004801103e2010c0d283f70bd201846714011800a188c0048007000200448da902d03e6317c00b825720d20554009908c802f001c0028009002246d481681f3044e005c0d2802104d6488c0eb866d003a2e247f1810118762caa00ec93120d230ec7e692808023) (q (ReplayFast.packedGroup 3 0x28414b819f03c200244bf838f241609fc40f89731f8e0f9408a812917862522004c003035207cc003862b084a028414b81a703fa46e44b98001000a22f44a4833f1885001e001819f03c2248c1bb838d000e25fc0d381a903ea07f449e8401002a255c09683330c4a03440808d68800f067c0f089531245001600184250439000e0d280011056002400180050336001c0d28675205a43f400094f90492024a004c003000a066c003914b001e069400680fd21fa41e400094f9049203a46994007800a000400194f90cf21252002c0010006066c00290c711b601d2002c39f000604240cd804307ee17a40c2818f00cd) (ReplayFast.packedGroup 2 0xe000400481f503e6067c0028a25152203ac96e875f0ec61f04395857d000200140608003033e109400584b108ba163c03e8031094d0026003819f154600040918004800f0ddc0008fbb0009000600081a5105500160d28007000a0ff4001862b084a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30825 : (runProg 6 (evenMask 217) (s30825,get4 s30825 0) p30825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h62 h64 h76 h79 h80 h88 h103 h108 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5472,Z985,Z985⟩,⟨Z1789,Z6606,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z7380 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z148,(R (R Z4362 u62 62) u126 126),Z148,Z148⟩,⟨Z1187,(R (R Z5700 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1963,Z6840,Z1963,Z1963⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7613 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4701 u62 62) u126 126),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1396,Z6058,Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R Z7019 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3237 u47 47),(R Z7705 u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5317,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1528 93),Z6444,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z7220 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3540,(R Z7820 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),Z5532,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1826,Z6664,Z1826,Z1826⟩,⟨(R u120 Z2660 120),(R (R Z7503 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4466,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1292 93),Z5746,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1990 39),(R (R Z6868 u64 64) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2982,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z388 80),Z4794,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1418,Z6148,Z1418,Z1418⟩,⟨Z2230,(R (R Z7083 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3326,Z7733,Z3326,Z3326⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5356,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1583 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z7259,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),Z5592,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z6766,Z1848,Z1848⟩,⟨(R Z2757 u56 56),(R Z7532 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4530,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1341,Z5802,Z1341,Z1341⟩,⟨(R Z2056 u56 56),Z6926,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3041,(R (R Z7664 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z466 14),Z4826,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u76 Z1456 76),Z6252,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2253,Z7119,Z2253,Z2253⟩,⟨Z3395,(R Z7762 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z906,Z5397,Z906,Z906⟩,⟨(R u80 Z1648 80),Z6512,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2519 113),Z7311,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4306 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,(R (R Z5641 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z6817 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,Z7578,Z2828,Z2828⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4614 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z6985 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3062 60),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4858,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z6392,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z7154 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z7786 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z934,Z5442,Z934,Z934⟩,⟨Z1736,Z6564,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z7343,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z991,Z5480,Z991,Z991⟩,⟨(R Z1813 u103 103),(R Z6630 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z7385,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z165 u12 12),Z4374,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1195 u88 88),(R (R Z5715 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R Z6847 u64 64),Z1969,Z1969⟩,⟨Z2916,Z7619,Z2916,Z2916⟩⟩,⟨⟨Z354,(R (R Z4730 u62 62) u126 126),Z354,Z354⟩,⟨Z1404,(R Z6076 u108 108),Z1404,Z1404⟩,⟨(R Z2188 u108 108),Z7025,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3260,Z7710,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5329,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3572,(R Z7824 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3911,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5542,Z1023,Z1023⟩,⟨Z1830,Z6704,Z1830,Z1830⟩,⟨Z2670,(R (R Z7507 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z4492,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z5759 u62 62) u126 126),Z1307,Z1307⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6873 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7646 u24 24) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z397 80),Z4800,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u60 Z1426 60),(R (R Z6186 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z7099,Z2235,Z2235⟩,⟨Z3333,(R Z7740 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z5363,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R Z1604 u79 79),(R (R Z6486 u24 24) u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1057 29),Z5601,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1856,Z6795,Z1856,Z1856⟩,⟨(R u120 Z2772 120),(R Z7549 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4546 u62 62) u126 126),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1348,(R (R Z5841 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z6963,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3045,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4836 u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),Z6272,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u12 12),Z7125,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3417,Z7770,Z3417,Z3417⟩⟩,⟨⟨Z921,(R (R Z5410 u62 62) u126 126),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6532 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z7321,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z5653,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,(R (R Z6821 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u120 Z2868 120),Z7582,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u15 Z305 15),Z4650,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1370,(R Z6002 u108 108),Z1370,Z1370⟩,⟨Z2145,(R Z6991 u64 64),Z2145,Z2145⟩,⟨(R u60 Z3072 60),Z7689,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4866 u62 62) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z6406,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R Z7162 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7799 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z959,(R (R Z5452 u62 62) u126 126),Z959,Z959⟩,⟨Z1751,Z6572,Z1751,Z1751⟩,⟨(R u113 Z2556 113),Z7350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z5501 u62 62) u126 126),Z998,Z998⟩,⟨Z1818,(R Z6640 u108 108),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7490,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4416 u62 62) u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1199 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,(R Z6855 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4785,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,Z6092,Z1409,Z1409⟩,⟨Z2199,Z7044,Z2199,Z2199⟩,⟨(R u120 Z3299 120),(R Z7716 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5340,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6462 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7240,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3589,(R (R Z7832 u64 64) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5570 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1834,Z6723,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4508 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R (R Z5772 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u39 Z2034 39),Z6895,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2999,(R (R Z7654 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4811 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1441,(R Z6208 u108 108),Z1441,Z1441⟩,⟨(R Z2239 u108 108),(R (R Z7107 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,(R Z7747 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5372,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6494,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7275 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨Z87,Z4254,Z87,Z87⟩,⟨(R u93 Z1082 93),Z5610,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z6803,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2785 u126 126),(R Z7565 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z285,Z4568,Z285,Z285⟩,⟨Z1352,Z5856,Z1352,Z1352⟩,⟨(R u120 Z2076 120),(R (R Z6974 u24 24) u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3049 u124 124),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4842,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),Z6288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7138 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3428,(R Z7775 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z926,Z5431,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z5661 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1946,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1946,Z1946⟩,⟨(R u120 Z2874 120),Z7599,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4666 u62 62) u126 126),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1382,Z6016,Z1382,Z1382⟩,⟨Z2156,Z7001,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7694,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4875,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,Z6414,Z1500,Z1500⟩,⟨Z2329,(R Z7181 u108 108),Z2329,Z2329⟩,⟨Z3498,Z7804,Z3498,Z3498⟩⟩,⟨⟨Z968,Z5457,Z968,Z968⟩,⟨Z1756,Z6580,Z1756,Z1756⟩,⟨Z2575,Z7364,Z2575,Z2575⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z5522,Z1005,Z1005⟩,⟨Z1822,(R (R Z6652 u64 64) u108 108),Z1822,Z1822⟩,⟨Z2628,Z7498,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z182 76),Z4446,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1261 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1983 39),Z6861,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,(R (R Z7638 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z381 80),Z4789,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1413,(R (R Z6123 u24 24) u88 88),Z1413,Z1413⟩,⟨(R Z2211 u47 47),(R (R Z7056 u24 24) u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5347,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z6470 u24 24) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),(R Z7247 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3613,(R Z7842 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R (R Z5586 u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z6735,Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z7517,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4518,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1329,(R (R Z5781 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2041,(R (R Z6920 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u60 Z3009 60),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4817,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1447 76),Z6244,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u60 Z2245 60),(R (R Z7112 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3357,(R (R Z7753 u64 64) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5380 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z6502,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z7281,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4266,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5620,Z1101,Z1101⟩,⟨(R Z1869 u108 108),Z6809,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2817 120),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4586,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1356,(R (R Z5982 u24 24) u88 88),Z1356,Z1356⟩,⟨Z2107,(R (R Z6980 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u60 Z3055 60),(R (R Z7679 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4848,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),(R (R Z6356 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z7146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R (R Z7781 u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z930,Z5436,Z930,Z930⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4342,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),(R (R Z5678 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,⟨(R u120 Z2883 120),Z7606,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z332,(R (R Z4686 u62 62) u126 126),Z332,Z332⟩,⟨Z1388,Z6036,Z1388,Z1388⟩,⟨Z2179,(R Z7009 u108 108),Z2179,Z2179⟩,⟨Z3211,(R Z7698 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4893,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z7208 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R Z7816 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z979,Z5463,Z979,Z979⟩,⟨Z1762,(R Z6598 u64 64),Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z7376 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,Z5474,Z986,Z986⟩,⟨Z1799,Z6608,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R Z7381 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z160,(R (R Z4364 u62 62) u126 126),Z160,Z160⟩,⟨Z1191,(R (R Z5707 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1966,(R Z6841 u108 108),Z1966,Z1966⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7614 u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4702 u62 62) u126 126),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1400,Z6060,Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R Z7020 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3242,Z7706,Z3242,Z3242⟩⟩,⟨⟨(R u76 Z605 76),Z5318,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1531 93),(R (R Z6450 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z7221,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3542,(R Z7821 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,Z5537,Z1017,Z1017⟩,⟨Z1827,Z6668,Z1827,Z1827⟩,⟨(R u120 Z2661 120),(R (R Z7504 u24 24) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z190,Z4470,Z190,Z190⟩,⟨(R u93 Z1293 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1993 39),Z6869,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2992,(R (R Z7643 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4797 u62 62) u126 126),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u60 Z1420 60),Z6180,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z7089,Z2231,Z2231⟩,⟨Z3327,(R Z7734 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5358,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),(R Z7264 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R Z5596 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1850,Z6770,Z1850,Z1850⟩,⟨(R u120 Z2763 120),Z7533,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z263,Z4532,Z263,Z263⟩,⟨Z1342,(R (R Z5805 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2067,(R (R Z6947 u24 24) u88 88),Z2067,Z2067⟩,⟨Z3042,(R (R Z7665 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z476 14),Z4827,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1461 u124 124),Z6260,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2254 60),Z7120,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3399,Z7763,Z3399,Z3399⟩⟩,⟨⟨Z907,(R (R Z5401 u62 62) u126 126),Z907,Z907⟩,⟨(R u80 Z1651 80),Z6516,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2521 113),(R Z7313 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4308 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,(R (R Z5645 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u109 Z1917 109),(R (R Z6818 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z7579,Z2831,Z2831⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4615 u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1362,Z5996,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6986,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3066 60),(R (R Z7685 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4861,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),Z6396,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z7155 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R Z7795 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z936,Z5443,Z936,Z936⟩,⟨Z1737,(R Z6566 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z7345,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,Z5488,Z992,Z992⟩,⟨(R Z1814 u103 103),(R Z6632 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z7386,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z166 u12 12),Z4378,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1196 u88 88),Z5716,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z6848,Z1971,Z1971⟩,⟨(R u113 Z2921 113),Z7620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,(R (R Z4731 u62 62) u126 126),Z357,Z357⟩,⟨Z1406,Z6078,Z1406,Z1406⟩,⟨Z2189,(R Z7026 u64 64),Z2189,Z2189⟩,⟨Z3261,(R Z7712 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5330,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z6456 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3574,(R (R Z7826 u64 64) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R (R Z5549 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1831,(R (R Z6719 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u120 Z2673 120),(R (R Z7508 u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4494,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1310,Z5760,Z1310,Z1310⟩,⟨Z2030,(R Z6882 u64 64),Z2030,Z2030⟩,⟨(R Z2996 u124 124),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4801,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 Z1428 60),Z6190,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2236 u108 108),(R Z7100 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R Z7741 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z830,Z5366,Z830,Z830⟩,⟨Z1606,(R (R Z6488 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z7272 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4043 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5603,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R Z6799 u108 108),Z1857,Z1857⟩,⟨(R u120 Z2773 120),Z7552,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z276,(R (R Z4547 u62 62) u126 126),Z276,Z276⟩,⟨Z1349,(R (R Z5845 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u120 Z2072 120),(R Z6964 u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3046 u124 124),(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4837,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1476 29),Z6278,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),(R Z7127 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩,⟨⟨Z922,Z5411,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6534,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7323,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z5654,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,(R (R (R Z6822 u24 24) u88 88) u108 108),Z1937,Z1937⟩,⟨(R u120 Z2869 120),Z7585,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u15 Z308 15),Z4652,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1374,(R Z6004 u108 108),Z1374,Z1374⟩,⟨Z2150,Z6992,Z2150,Z2150⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7690 u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4867,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z6408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z7171 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,(R Z7800 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z960,Z5453,Z960,Z960⟩,⟨Z1752,(R Z6574 u108 108),Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z7361 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z5502,Z999,Z999⟩,⟨Z1819,(R Z6644 u108 108),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z7492,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4418,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,Z5724,Z1200,Z1200⟩,⟨Z1975,(R Z6856 u108 108),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4786,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,Z6096,Z1410,Z1410⟩,⟨Z2205,(R Z7046 u108 108),Z2205,Z2205⟩,⟨(R u120 Z3310 120),(R (R Z7717 u64 64) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5341,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z6464 u24 24) u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7241 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3591,(R Z7836 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z5575 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1835,(R Z6724 u108 108),Z1835,Z1835⟩,⟨(R u113 Z2713 113),Z7512,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z5773,Z1323,Z1323⟩,⟨(R u39 Z2035 39),(R (R Z6905 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z3000 60),(R (R Z7655 u24 24) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4812,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1442 76),Z6212,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2240 u108 108),(R (R Z7109 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7748 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5373,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6496,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4256,Z88,Z88⟩,⟨(R u93 Z1083 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),(R Z6805 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,(R (R Z7567 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z286,(R (R Z4582 u62 62) u126 126),Z286,Z286⟩,⟨Z1353,(R (R Z5862 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2078 u103 103),(R (R (R Z6975 u24 24) u88 88) u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z3050 u124 124),(R (R Z7675 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4843,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),Z6350,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z7139,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R Z7776 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z927,Z5432,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6542 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7333 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4332,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5662,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z6829,Z1948,Z1948⟩,⟨(R u120 Z2877 120),Z7602,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z4667 u62 62) u126 126),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1383,Z6020,Z1383,Z1383⟩,⟨Z2159,(R Z7002 u108 108),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7695,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4887 u62 62) u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),Z6416,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7805,Z3500,Z3500⟩⟩,⟨⟨Z969,Z5458,Z969,Z969⟩,⟨Z1759,Z6586,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z7367,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z5523,Z1009,Z1009⟩,⟨Z1823,Z6656,Z1823,Z1823⟩,⟨(R u60 Z2637 60),(R Z7500 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4462 u62 62) u126 126),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1281 93),Z5738,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),(R Z6862 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z2950 60),(R (R Z7639 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z383,Z4790,Z383,Z383⟩,⟨Z1414,(R (R Z6124 u24 24) u88 88),Z1414,Z1414⟩,⟨(R Z2212 u47 47),Z7060,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z5350 u62 62) u126 126),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6472 u24 24) u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u80 Z2476 80),Z7249,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3614,(R Z7852 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z5588,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1843,(R (R Z6736 u24 24) u88 88),Z1843,Z1843⟩,⟨Z2731,Z7519,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z255 14),Z4520,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1330,Z5782,Z1330,Z1330⟩,⟨Z2043,Z6923,Z2043,Z2043⟩,⟨Z3018,(R (R (R Z7660 u24 24) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4819,Z455,Z455⟩,⟨Z1450,(R (R Z6246 u24 24) u88 88),Z1450,Z1450⟩,⟨Z2247,(R (R Z7115 u24 24) u88 88),Z2247,Z2247⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5381,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z6504,Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z7282 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4269,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z5623 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1870 u108 108),(R Z6811 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2818 120),(R (R Z7572 u24 24) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4588,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1357,(R (R Z5984 u24 24) u88 88),Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3056 60),(R (R Z7680 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,Z4850,Z512,Z512⟩,⟨(R u93 Z1489 93),Z6360,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z7150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,Z7783,Z3458,Z3458⟩⟩,⟨⟨Z931,Z5437,Z931,Z931⟩,⟨Z1725,Z6555,Z1725,Z1725⟩,⟨(R u113 Z2549 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3725⟩⟩,⟨⟨⟨Z139,Z4346,Z139,Z139⟩,⟨(R Z1170 u24 24),(R (R Z5691 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,Z6834,Z1957,Z1957⟩,⟨(R u120 Z2887 120),Z7607,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4687 u62 62) u126 126),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1391,Z6046,Z1391,Z1391⟩,⟨Z2180,Z7010,Z2180,Z2180⟩,⟨(R (R Z3232 u47 47) u64 64),Z7699,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4896 u62 62) u126 126),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6434,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7209,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3512,(R Z7817 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z980,Z5464,Z980,Z980⟩,⟨Z1763,(R Z6600 u64 64),Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z7377 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z988,Z5476,Z988,Z988⟩,⟨Z1800,Z6620,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z163 u12 12),Z4366,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1192,Z5708,Z1192,Z1192⟩,⟨Z1967,Z6842,Z1967,Z1967⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7615 u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4703 u62 62) u126 126),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1401,Z6066,Z1401,Z1401⟩,⟨(R Z2186 u108 108),(R (R Z7021 u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3258,Z7707,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5322,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z6451 u24 24) u88 88),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7224,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3564,(R (R Z7822 u64 64) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5540 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1828,Z6680,Z1828,Z1828⟩,⟨(R u120 Z2666 120),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z194,Z4475,Z194,Z194⟩,⟨(R u93 Z1299 93),Z5754,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),Z6871,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7644 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z392,Z4798,Z392,Z392⟩,⟨(R u60 Z1422 60),Z6182,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2232,(R (R Z7095 u24 24) u88 88),Z2232,Z2232⟩,⟨Z3328,Z7735,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5361 u62 62) u126 126),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z7265 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5598,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6793,Z1851,Z1851⟩,⟨(R u120 Z2764 120),(R Z7546 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4534,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1344,(R (R Z5809 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u120 Z2068 120),Z6956,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3043,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z477 14),Z4829,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1468 29),(R Z6266 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2256 60),(R Z7121 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z908,Z5402,Z908,Z908⟩,⟨(R Z1654 u88 88),Z6524,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,Z7314,Z2522,Z2522⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4310,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z5646,Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R (R Z6819 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2839 u103 103),Z7580,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z300,(R (R Z4616 u62 62) u126 126),Z300,Z300⟩,⟨Z1368,Z5998,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6987,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4862,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7797 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z941,Z5445,Z941,Z941⟩,⟨Z1749,(R Z6568 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z7346 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R (R Z5492 u62 62) u126 126),Z993,Z993⟩,⟨Z1815,(R Z6636 u108 108),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z7396 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4384,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1197 u88 88),Z5718,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,(R Z6849 u108 108),Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R Z7622 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z360,(R (R Z4732 u62 62) u126 126),Z360,Z360⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨Z2197,(R Z7035 u64 64),Z2197,Z2197⟩,⟨Z3263,(R Z7714 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5335,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z6458 u24 24) u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2435,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2435,Z2435⟩,⟨Z3575,(R Z7830 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5550,Z1025,Z1025⟩,⟨Z1832,Z6720,Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R (R Z7509 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4506 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,Z5768,Z1311,Z1311⟩,⟨(R u39 Z2031 39),(R (R Z6889 u24 24) u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2997 u126 126),(R (R Z7652 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z406,Z4802,Z406,Z406⟩,⟨(R u60 Z1431 60),Z6192,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),Z7101,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,Z7742,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5368,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),(R Z7273 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4044 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6800,Z1860,Z1860⟩,⟨(R u120 Z2776 120),Z7554,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z277,Z4550,Z277,Z277⟩,⟨Z1350,(R (R Z5852 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u120 Z2073 120),(R (R Z6971 u24 24) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3047 u124 124),(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4838,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1477 29),Z6284,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z7134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3424,Z7773,Z3424,Z3424⟩⟩,⟨⟨Z923,(R (R Z5417 u62 62) u126 126),Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7325 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z5656,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R (R Z6823 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u120 Z2871 120),(R Z7596 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4654,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1380,Z6006,Z1380,Z1380⟩,⟨Z2151,(R Z6994 u108 108),Z2151,Z2151⟩,⟨(R (R u60 Z3077 60) u64 64),Z7692,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z554,Z4871,Z554,Z554⟩,⟨(R u93 Z1498 93),Z6410,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R Z7801 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z962,Z5454,Z962,Z962⟩,⟨Z1753,(R Z6576 u108 108),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z7362,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z5508 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1820,(R Z6648 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z7494 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4426,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨Z1976,Z6857,Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4787,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1411,Z6118,Z1411,Z1411⟩,⟨Z2209,Z7047,Z2209,Z2209⟩,⟨(R (R Z3313 u124 124) u126 126),Z7718,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5343,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1566 29),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7242,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3595,Z7840,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,(R (R Z5579 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1836,Z6725,Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R Z7515 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4512,Z244,Z244⟩,⟨Z1327,Z5774,Z1327,Z1327⟩,⟨(R u39 Z2037 39),(R Z6910 u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u60 Z3005 60),(R (R Z7657 u24 24) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,Z6216,Z1444,Z1444⟩,⟨Z2241,(R (R Z7110 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3352,(R Z7749 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6498,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z7278,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4258,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z5616,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1867,(R (R Z6806 u24 24) u88 88),Z1867,Z1867⟩,⟨(R u39 Z2807 39),(R (R Z7569 u24 24) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z289,(R (R Z4583 u62 62) u126 126),Z289,Z289⟩,⟨Z1354,(R (R Z5868 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2083,(R (R Z6978 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3051,(R (R Z7676 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z501 76),Z4844,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),Z6352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z7144 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R Z7778 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z928,Z5433,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6544 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z5670 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1951,Z6831,Z1951,Z1951⟩,⟨(R u120 Z2878 120),(R Z7604 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4668 u62 62) u126 126),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1384,Z6024,Z1384,Z1384⟩,⟨Z2170,Z7003,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7696 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4888,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),(R Z6422 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z7202,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3503,Z7806,Z3503,Z3503⟩⟩,⟨⟨Z970,Z5459,Z970,Z970⟩,⟨Z1760,Z6588,Z1760,Z1760⟩,⟨(R u49 Z2578 49),(R Z7370 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u24 24),Z5526,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1824,Z6660,Z1824,Z1824⟩,⟨(R u60 Z2648 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4463 u62 62) u126 126),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1286 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),(R Z6863 u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u60 Z2961 60),(R (R Z7640 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 Z384 80),Z4792,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1415,Z6126,Z1415,Z1415⟩,⟨(R Z2214 u47 47),(R Z7061 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3323,Z7730,Z3323,Z3323⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5352,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),(R (R Z6474 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R Z7256 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z5589,Z1039,Z1039⟩,⟨Z1845,Z6737,Z1845,Z1845⟩,⟨Z2734,Z7520,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z256 14),Z4526,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1333,(R (R Z5788 u62 62) u126 126),Z1333,Z1333⟩,⟨Z2045,Z6924,Z2045,Z2045⟩,⟨Z3037,(R (R Z7661 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z459,(R (R Z4824 u62 62) u126 126),Z459,Z459⟩,⟨(R u76 Z1451 76),(R (R Z6248 u24 24) u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2248 60),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3392,Z7756,Z3392,Z3392⟩⟩,⟨⟨Z883,Z5383,Z883,Z883⟩,⟨(R u80 Z1642 80),(R Z6506 u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4274,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),Z5624,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6812,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2820 120),(R (R Z7576 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z296,Z4602,Z296,Z296⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6982,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4852,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1490 93),Z6368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z7152 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,Z7784,Z3460,Z3460⟩⟩,⟨⟨Z932,Z5438,Z932,Z932⟩,⟨Z1733,Z6556,Z1733,Z1733⟩,⟨(R u113 Z2550 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3726⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨(R Z1172 u24 24),Z5692,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,(R Z6838 u64 64),Z1960,Z1960⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7608,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4688 u62 62) u126 126),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1394,(R (R Z6054 u24 24) u88 88),Z1394,Z1394⟩,⟨Z2182,(R Z7016 u108 108),Z2182,Z2182⟩,⟨(R (R Z3234 u47 47) u64 64),Z7702,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4897,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6436,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7216,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3528,(R Z7818 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z983,Z5466,Z983,Z983⟩,⟨Z1765,(R Z6602 u108 108),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7378 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R (R Z5479 u62 62) u126 126),Z989,Z989⟩,⟨(R Z1812 u103 103),Z6624,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z7383,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z164,Z4370,Z164,Z164⟩,⟨Z1193,Z5710,Z1193,Z1193⟩,⟨Z1968,Z6845,Z1968,Z1968⟩,⟨(R u49 Z2907 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z353,(R (R Z4704 u62 62) u126 126),Z353,Z353⟩,⟨Z1403,(R Z6074 u108 108),Z1403,Z1403⟩,⟨Z2187,Z7024,Z2187,Z2187⟩,⟨Z3259,Z7709,Z3259,Z3259⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5325 u62 62) u126 126),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1553,(R (R Z6452 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z7227 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3566,(R Z7823 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1019,Z5541,Z1019,Z1019⟩,⟨Z1829,Z6692,Z1829,Z1829⟩,⟨(R u120 Z2667 120),(R (R Z7506 u24 24) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4490,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z5755,Z1304,Z1304⟩,⟨(R (R u39 Z1999 39) u47 47),Z6872,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7645 u24 24) u88 88) u108 108),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z394 80),Z4799,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1424,Z6184,Z1424,Z1424⟩,⟨Z2233,Z7096,Z2233,Z2233⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5362,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z7266,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4041 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),Z5599,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,(R (R Z6794 u24 24) u88 88),Z1854,Z1854⟩,⟨Z2770,(R Z7547 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4545 u62 62) u126 126),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1347,(R (R Z5816 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2069,(R (R Z6959 u24 24) u88 88),Z2069,Z2069⟩,⟨Z3044,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z478 14),Z4831,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1472 29),(R Z6268 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2259 60),Z7122,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3413,(R Z7769 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z920,Z5407,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5652 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1924,(R (R Z6820 u24 24) u88 88),Z1924,Z1924⟩,⟨(R u120 Z2867 120),(R Z7581 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u15 Z302 15),Z4620,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1369,Z6000,Z1369,Z1369⟩,⟨Z2136,Z6989,Z2136,Z2136⟩,⟨(R u60 Z3068 60),Z7688,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4863,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),(R (R Z6404 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z7160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R Z7798 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z958,Z5447,Z958,Z958⟩,⟨Z1750,Z6570,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z7347,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z5497 u62 62) u126 126),Z997,Z997⟩,⟨(R Z1817 u103 103),(R Z6638 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4415 u62 62) u126 126),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),Z5720,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,Z6850,Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,Z4784,Z366,Z366⟩,⟨Z1408,Z6086,Z1408,Z1408⟩,⟨Z2198,(R (R Z7041 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u120 Z3298 120),(R Z7715 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5339,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z6460 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7238,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3577,(R (R Z7831 u64 64) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R Z5557 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1833,Z6722,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4507 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5769,Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z6890,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7653 u24 24) u88 88) u108 108),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4804,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z6196,Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z7103,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7745,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5371 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7274 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5608,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z6801,Z1863,Z1863⟩,⟨Z2779,(R Z7556 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z283,Z4556,Z283,Z283⟩,⟨Z1351,(R (R Z5855 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u120 Z2075 120),(R (R Z6973 u24 24) u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3048 u124 124),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z495,Z4840,Z495,Z495⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6286,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z7137,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3427,Z7774,Z3427,Z3427⟩⟩,⟨⟨Z924,(R (R Z5429 u62 62) u126 126),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z7326,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4325,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5658,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R (R Z6826 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u120 Z2872 120),(R Z7598 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4656,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1381,Z6008,Z1381,Z1381⟩,⟨Z2152,Z6995,Z2152,Z2152⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7693,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z558,(R (R Z4874 u62 62) u126 126),Z558,Z558⟩,⟨(R u93 Z1499 93),Z6412,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z7179,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R (R Z7802 u64 64) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z967,Z5455,Z967,Z967⟩,⟨Z1755,Z6578,Z1755,Z1755⟩,⟨Z2574,(R Z7363 u108 108),Z2574,Z2574⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z5519 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1821,(R (R Z6650 u64 64) u108 108),Z1821,Z1821⟩,⟨Z2626,Z7495,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z181 76),Z4442,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1255 29),Z5733,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1978 39),Z6860,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2942,(R (R Z7637 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z380,Z4788,Z380,Z380⟩,⟨Z1412,(R (R Z6122 u24 24) u88 88),Z1412,Z1412⟩,⟨(R Z2210 u47 47),Z7050,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,Z7720,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z5345,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u80 Z2470 80),Z7245,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3596,(R Z7841 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z5580,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,Z6734,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z7516,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4516,Z247,Z247⟩,⟨Z1328,(R (R Z5777 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u39 Z2039 39),Z6911,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u60 Z3006 60),(R (R Z7658 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1445 76),Z6224,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2243,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2243,Z2243⟩,⟨Z3355,(R Z7751 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6500,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z7280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4260,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z5619,Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z6807,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2815 120),(R (R Z7570 u24 24) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z292,(R (R Z4584 u62 62) u126 126),Z292,Z292⟩,⟨Z1355,(R (R Z5907 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3054 60),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z505,(R (R Z4847 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1487 93),(R (R Z6354 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z7145 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R Z7779 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z929,Z5434,Z929,Z929⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4336,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z5671,Z1167,Z1167⟩,⟨Z1954,(R Z6832 u108 108),Z1954,Z1954⟩,⟨(R u120 Z2880 120),(R Z7605 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z329,Z4676,Z329,Z329⟩,⟨Z1385,(R Z6028 u64 64),Z1385,Z1385⟩,⟨Z2171,Z7007,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7697,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4892 u62 62) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6424 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7203 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩,⟨⟨Z971,(R (R Z5462 u62 62) u126 126),Z971,Z971⟩,⟨Z1761,Z6596,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z7375,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1011 u24 24),(R (R Z5530 u62 62) u126 126),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,Z6663,Z1825,Z1825⟩,⟨(R Z2651 u56 56),(R (R Z7502 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z186,(R (R Z4464 u62 62) u126 126),Z186,Z186⟩,⟨(R u93 Z1287 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),(R Z6866 u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z2962 60),(R (R Z7641 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z386,Z4793,Z386,Z386⟩,⟨(R u60 Z1417 60),Z6138,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,Z7082,Z2229,Z2229⟩,⟨Z3325,(R Z7731 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5353,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),(R Z7258 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),Z5591,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7521 u64 64),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u14 Z261 14),Z4528,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1335,(R (R Z5800 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2048,(R Z6925 u108 108),Z2048,Z2048⟩,⟨Z3038,(R (R Z7662 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z465 14),Z4825,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1453 76),Z6250,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 Z2250 60),Z7118,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3393,(R Z7758 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z894,(R (R Z5388 u62 62) u126 126),Z894,Z894⟩,⟨(R u80 Z1644 80),(R Z6508 u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5636 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6815,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2822 120),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4613 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1359,Z5990,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6984,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3061 60),(R (R Z7682 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4857 u62 62) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1491 93),Z6388,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z7153 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,Z7785,Z3462,Z3462⟩⟩,⟨⟨Z933,(R (R Z5441 u62 62) u126 126),Z933,Z933⟩,⟨Z1735,Z6560,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3729⟩⟩,⟨⟨⟨Z147,Z4352,Z147,Z147⟩,⟨Z1186,(R (R Z5696 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1962,Z6839,Z1962,Z1962⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7612 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4690,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1395,(R (R Z6056 u24 24) u88 88),Z1395,Z1395⟩,⟨(R Z2183 u108 108),(R Z7017 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7704 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4903 u62 62) u126 126),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),Z6440,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z7218,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3536,(R Z7819 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z984,(R (R Z5471 u62 62) u126 126),Z984,Z984⟩,⟨(R u39 Z1770 39),(R Z6604 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R Z7379 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30825 ok30825)
