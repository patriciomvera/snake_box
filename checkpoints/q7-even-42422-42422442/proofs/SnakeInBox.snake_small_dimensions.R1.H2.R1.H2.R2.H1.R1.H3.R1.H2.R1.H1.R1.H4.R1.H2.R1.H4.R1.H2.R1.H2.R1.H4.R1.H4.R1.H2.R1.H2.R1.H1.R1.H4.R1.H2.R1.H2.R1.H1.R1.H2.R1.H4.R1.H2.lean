import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s30790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 1144031961552699459) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 9371864819434403758126) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7305649324896429572116) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490266245) (lf 107212853936156) (lf 13490266245) (lf 13490266245)) (node (lf 61026049777679) (lf 1008911879848591424) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8265060189303468556360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 1071971067906097184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 945853788350218387) (lf 1144000075715338268) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 7527172387765978988572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 138000521789476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135256306679992) (lf 1153022670817132582) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 121506572181645) (lf 1008905279020490804) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 9371729710346070769708) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130534363923857512) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 8560226106682844512324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 774711505085366312) (lf 11879653541) (lf 11879653541)) (node (lf 117111478853765) (lf 9371810779537410097204) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121271134789642) (lf 109962102767688) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8781505959783715618958) (lf 1144037460855996512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747471) (lf 1130484879725854732) (lf 7449747471) (lf 7449747471)) (node (lf 7986896979) (lf 882802294994272292) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136316053) (lf 954855490918711336) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091735) (lf 6715389554328785485864) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1130517866820010022) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 1098979475960266808) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 1144021519950659638) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 7527136367765052981292) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 96766418747404) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 1153051260267364422) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 954857689203769388) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7822284278442500816950) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 96768029392928) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 139648178307139) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1130531059349127182) (lf 5436448841) (lf 5436448841)) (node (lf 1103514964915290292) (lf 8560172045895129923620) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893331) (lf 900827139401121836) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542185) (lf 7084369471799921393704) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 138005219508342) (lf 778267) (lf 778267)) (node (lf 3260675) (lf 140750777352262) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063557) (lf 1144021520621748288) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 9371900847131911159852) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1153022669072302092) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 1153052362329145452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 918833290231250996) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 7822320312737077985344) (lf 14027399365) (lf 14027399365)) (node (lf 130307833233612) (lf 891813885987192864) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1712271) (lf 900809546141335580) (lf 1712271) (lf 1712271)) (node (lf 93091568025198314593337364) (lf 7896017197248293535772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8781695104366632828964) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1008901984982138926) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 9371846801737359360040) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 140754334285892) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 140753461706862) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952419553314) (lf 963882476215304259) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702560) (lf 7896026214343152943150) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7047258149) (lf 8781388847497343172622) (lf 7047258149) (lf 7047258149)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3178841) (lf 548871) (lf 548871)) (node (lf 1333096278779019300) (lf 756690509506084892) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8781388850795878055956) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490266265) (lf 107213927677996) (lf 13490266265) (lf 13490266265)) (node (lf 11142328850567594852366) (lf 963880281621315656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 9371900862525073948744) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 1108015258624950304) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10182981059645083369476) (lf 783718705078321192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 9371846795140289593372) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151175) (lf 1130512369127571492) (lf 5839151175) (lf 5839151175)) (node (lf 2056435) (lf 8781587019075087368230) (lf 2056435) (lf 2056435))) (node (node (lf 120958896808076) (lf 1144021519816441908) (lf 120958896808076) (lf 120958896808076)) (node (lf 1466539) (lf 7822230229749414133804) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1130534364192292972) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 8781713136357328388164) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 900812294651969576) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 9371846808334429126708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1153055654958497812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 112160387203139) (lf 13758472331) (lf 13758472331)) (node (lf 11879702701) (lf 7379454319987958022172) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588385046542) (lf 1130517865075179532) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880243) (lf 1062946280089419812) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 963877533915988008) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 7822194198753371848744) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167561) (lf 1130538757541249062) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 936856486444400708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 9371810775139363586092) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 1107962482066194444) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 8781695128555888640080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 15771984011) (lf 810743600639279150) (lf 15771984011) (lf 15771984011)) (node (lf 5436416071) (lf 7822320307239519846454) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234301610) (lf 96768163627040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215997189164187654) (lf 774708756574732316) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 1130493676355878932) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 8560181053094384680996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282175639) (lf 963864889196724268) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 7896026211044618059816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 1107999869354557520) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 954873085252239432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 6715425586424339398702) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 1153052355886694412) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1144013271600185396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 7822338327135587500096) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 936856480001851424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14027202701) (lf 918820090991370268) (lf 14027202701) (lf 14027202701)) (node (lf 103916265447589) (lf 7379517370382741323804) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241820741) (lf 1130533258909286422) (lf 6241820741) (lf 6241820741)) (node (lf 16577896681) (lf 9076870031144286797860) (lf 16577896681) (lf 16577896681))) (node (node (lf 221195) (lf 1144021519413788718) (lf 221195) (lf 221195)) (node (lf 12416524441) (lf 9371864816135868874792) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 1153029269094957112) (lf 3326229) (lf 3326229))) (node (node (lf 100617059377319) (lf 1008918479804039244) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744825) (lf 7527136368864564609070) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 891809492772634638) (lf 7852564549) (lf 7852564549)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 819740904289386524) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 891809493175287828) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 107214061895726) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 963882480644571212) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 7896161338824648720460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 1108019656671526944) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626131) (lf 819747502097350696) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 9371864809538799108124) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839052823) (lf 1130534359360454692) (lf 5839052823) (lf 5839052823)) (node (lf 208914457788476) (lf 1153052357631524902) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14899724438) (lf 918834390481076278) (lf 14899724438) (lf 14899724438)) (node (lf 1548349) (lf 7084369473998944649260) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1130537662861443182) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 1153055658179723332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 1008898685709058088) (lf 15637881001) (lf 15637881001)) (node (lf 5839069255) (lf 9371864822732938641460) (lf 5839069255) (lf 5839069255)) (node (lf 13282128667113555558440) (lf 7305649325995941199894) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988677) (lf 116561320018004) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766697) (lf 9371702679952213475356) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879004368910) (lf 1130537656284774412) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7852564533) (lf 140749300858916) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 1144006672785104936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 7527055300772736909352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189122443133012) (lf 138001998282822) (lf 189122443133012) (lf 189122443133012)) (node (lf 17249067201) (lf 1107993272284790852) (lf 17249067201) (lf 17249067201))) (node (node (lf 29139809902597) (lf 954868679756505152) (lf 29139809902597) (lf 29139809902597)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 9076861048134287851600) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 918829991696367662) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 7896125297933001785398) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 108863462883360) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222791) (lf 810737553593761820) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 7822203199355556839452) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 1130512368053829652) (lf 1728595) (lf 1728595)) (node (lf 13798732086115580952630) (lf 9076689887159191650340) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14429642899) (lf 1008900880973979692) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 7822284270745919422504) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 1099005864239333480) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 7822230230848925761582) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1107963581577822222) (lf 1925283) (lf 1925283)) (lf 3522881))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 954863186761908278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053954476615417994) (lf 7896161332227578953792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735143) (lf 1107993268392067104) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 963859940924637212) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 8264961085922410414108) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 11811422235) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 882802295128490022) (lf 16577798329) (lf 16577798329))) (node (node (lf 51129505521677) (lf 864790095440904244) (lf 51129505521677) (lf 51129505521677)) (node (lf 499739) (lf 6641611587432091074604) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 1130531063778312272) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8781713129760258621496) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 963886874261880899) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 9371810776238875213870) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 1153029266276384782) (lf 16443580645) (lf 16443580645)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 954848893110747164) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115941660810297348) (lf 7527136372163099492404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1107982275289464852) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 100065759223862) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1008922874964869204) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436432399) (lf 9371909871923351961676) (lf 5436432399) (lf 5436432399)) (node (lf 202317522370664) (lf 7674593222366639472676) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 99516339658901) (lf 900827139132686376) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 8265105201110486532124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 96768163627035) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 936849889374634040) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 158333969637404) (lf 1008906383028650038) (lf 158333969637404) (lf 158333969637404)) (node (lf 532541) (lf 7896026213243641315372) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 1153035867104346182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 3020251147) (lf 819749700382408748) (lf 3020251147) (lf 3020251147)) (node (lf 963880284776317062) (lf 9371909858729212428340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241449) (lf 140749300744214) (lf 15638241449) (lf 15638241449))) (node (node (lf 13758734477) (lf 123156242301024) (lf 13758734477) (lf 13758734477)) (node (lf 864788446912544936) (lf 7084324429206577840156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 663629) (lf 1130504671069667342) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 8781478931584518651940) (lf 16443662517) (lf 16443662517))) (node (node (lf 1252030384766599174) (lf 810742501865848876) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 130853695766555) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1062958375522631750) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1008911876090257472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 891809492638416908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211577) (lf 1153055658985029712) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 1144009973065302062) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 8265096208204882935862) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 134152230699040) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171597) (lf 878301993364799516) (lf 1171597) (lf 1171597)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 8781587017975575740452) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026202252887867526) (lf 864786790463569966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703145) (lf 7527172394363048755240) (lf 106115288703145) (lf 106115288703145)) (node (lf 1126021967398977738) (lf 1130531062973005892) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244301) (lf 1108015262517346412) (lf 3244301) (lf 3244301))) (node (node (lf 30239321546759) (lf 954875282128011340) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356228129) (lf 7084369475098456277038) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876069) (lf 7231862345302922264590) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 1384581) (lf 3539327) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 900825488791502912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 9371909865326282195008) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 1107994367903711264) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7822284264148849655836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 138004682096672) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886969) (lf 1071953479478394918) (lf 17248886969) (lf 17248886969))) (node (node (lf 85837127663781805736280084) (lf 954862087988478004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455200006170) (lf 7527055302971760164908) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 1130537660848177232) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1153055657374416952) (lf 3522845) (lf 3522845))) (node (node (lf 8486285992611741450374) (lf 1144030864524427348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 9371846805035894243374) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676933) (lf 1062930883167911956) (lf 15906676933) (lf 15906676933)) (lf 3440975))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 1144037461594194016) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 1384601) (lf 92369916723240) (lf 1384601) (lf 1384601)) (node (lf 11142112669538808283150) (lf 1144019868669952064) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939107644646129676) (lf 9371864833728054919240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017663206) (lf 1107999865461932064) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7822320292945868685340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1130504672546062372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999036600) (lf 1153029267886997542) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 103364630315148) (lf 1008913530995081268) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 1130537662458789992) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 8707800059272789360708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 810740302104395816) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377247941) (lf 7822320306140008218676) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 9003083046053221351444) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121271134789636) (lf 109961363914819) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781505959233624260750) (lf 6346436651858344083484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5033746447) (lf 138000521592844) (lf 5033746447) (lf 5033746447)) (node (lf 16577896691) (lf 891809494249029668) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 954870334661230632) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7084324435803647606824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 1130531060959739942) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 1107986675215024184) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 319523) (lf 900825483422728227) (lf 319523) (lf 319523)) (node (lf 499757) (lf 7822284272944942678060) (lf 499757) (lf 499757)) (node (lf 141302345474257) (lf 882782497342226444) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506477) (lf 1153052359779008582) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 963864888458526764) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 891802890870751264) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 139651064201342) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1130533258372415502) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 8781532974780047196196) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 918828892922937388) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291048) (lf 7379517376979811090472) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12765570287955020955674) (lf 17181925552) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3285391) (lf 1044949474571255888) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 8265105209906579554348) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 9076861010750892507148) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 1153055660864077932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 954862087250280500) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 7896107289032050409536) (lf 15638012101) (lf 15638012101)) (node (lf 130307833233580) (lf 1107986671322202144) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14027202703) (lf 900805692213452828) (lf 14027202703) (lf 14027202703)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933445) (lf 138000521674774) (lf 5704933445) (lf 5704933445)) (node (lf 140204310421687) (lf 9003074047650059616292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165338640532) (lf 1008901980485607470) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288604825) (lf 7822338313941447966760) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 140753864360052) (lf 3260687) (lf 3260687))) (node (node (lf 88859811084653856798556166) (lf 963882483530252364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669792) (lf 8264961095818015064110) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 9002749776382260445198) (lf 7852630117) (lf 7852630117)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 10920940896786378440740) (lf 774704908015599644) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663171) (lf 9371954891426951331886) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 792724803814735892) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812294652477572) (lf 95667712540707) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 11142328850567594819598) (lf 1008916277895102536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 8265105225299742343240) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630382) (lf 140753326932000) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 86321931657363) (lf 878297596123529256) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7822338307344378200092) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 936838887815544859) (lf 7986667603) (lf 7986667603)) (node (lf 2056427) (lf 8781713119864653971494) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651824268) (lf 864791194952532022) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056371) (lf 7896017206044386557996) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 1130537662727225452) (lf 1040479) (lf 1040479)) (node (lf 3326245) (lf 9076861041537218084932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 918826693161484328) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 7822338320538517733428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 891795194289324054) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 112163273506892) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783081) (lf 7527028272577902870556) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322920481182422974478) (lf 1130531059214909452) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16309182643) (lf 1071953479344177188) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641530511650192507012) (lf 1008898686447255592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 7895981175048344272936) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 140754334040102) (lf 6510272585) (lf 6510272585)) (node (lf 9445881521099197104318) (lf 1044942877501489220) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 7527172396562072010796) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 6125057699778824273932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522863) (lf 1153049061915164752) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 819750799894036526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 882796790993436704) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 783715955829489692) (lf 1171595) (lf 1171595)) (node (lf 8929043885775664726162) (lf 7084333436405832597532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 138000521658388) (lf 15101206733) (lf 15101206733)) (node (lf 13798732086116386390102) (lf 8707755005684329529380) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14429659287) (lf 963864884029186092) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974313) (lf 8264961092519480180776) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 1130533261190987832) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 140751448440912) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 963880277192015907) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 7084360467899201519662) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 6051198666989325418510) (lf 1892515) (lf 1892515)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 864791194214334518) (lf 130304812884133) (lf 130304812884133)) (node (lf 630859) (lf 7896125303430559924288) (lf 630859) (lf 630859)) (node (lf 130307430383788) (lf 1044942872669356064) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1712305) (lf 954852741669879836) (lf 1712305) (lf 1712305)) (node (lf 103916265447573) (lf 7527091322972686172188) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433477) (lf 1130537656955863062) (lf 7852433477) (lf 7852433477)) (node (lf 16577896633) (lf 1153052357497307172) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 7084382990303170461848) (lf 7896161319033439420456) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761933) (lf 1130537660177088582) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 1153030368606601272) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196615) (lf 1144026466477916236) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744817) (lf 7822284274044454305838) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 1107982274886811662) (lf 7852564517) (lf 7852564517)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 864776900563173404) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943860034904130) (lf 7822239241346715402292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 936845489449074708) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 98966986489908) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 1008918476918358092) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 8265096220299510841420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 140753998102560) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525670547) (lf 864783498371137576) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 7896161312436369653788) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986667543) (lf 1130537657895387172) (lf 7986667543) (lf 7986667543)) (node (lf 1711431637323710524) (lf 1153055656166457382) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14899724430) (lf 954863187500105782) (lf 14899724430) (lf 14899724430)) (node (lf 4362575925) (lf 7379517379178834346028) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 140753461166107) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 8560226107782356140102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 1144006674530418728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 7896161325630509187124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 7674584207470803320854) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758472325) (lf 117658684162134) (lf 13758472325) (lf 13758472325)) (node (lf 11879686313) (lf 6420241642551826022428) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 140754333827084) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 7305739405685070168100) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 1144021519011135528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 7895990182247599030312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 189121772027976) (lf 138002669371472) (lf 189121772027976) (lf 189121772027976)) (node (lf 141304358772929) (lf 140750643134532) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 29140078338053) (lf 954870336271843392) (lf 29140078338053) (lf 29140078338053)) (node (lf 864795044384964764) (lf 9371846803936382615596) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942181) (lf 8781388846397831544844) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 1153051260938453072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3277175) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 954858788715397166) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 8265060179407863906358) (lf 7047028805) (lf 7047028805)) (node (lf 893029) (lf 127555160834080) (lf 893029) (lf 893029))) (node (node (lf 1433743) (lf 878300893853155356) (lf 1433743) (lf 1433743)) (node (lf 29140480991253) (lf 7895990175650529263644) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1130517865612050452) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 1153030367264423972) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1144008874291871788) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 7896071247040891846696) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 140754334187576) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 140753059053672) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1144024267454660680) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 7896017207143898185774) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3441023) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 963870386016665654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 140750642249760) (lf 1040495) (lf 1040495))) (node (node (lf 3422724115) (lf 963856087936163868) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 9371765730346996776988) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 16845766688) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985321) (lf 891809494383247398) (lf 17248985321) (lf 17248985321))) (node (node (lf 33537050976269) (lf 900818886352863267) (lf 33537050976269) (lf 33537050976269)) (node (lf 516139) (lf 6715398563727063498796) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1130533262801600592) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 9076861034940148318264) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 963886881576763476) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 7527172397661583638574) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 963856092365504540) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 140749300727828) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 105564056256576) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1144030863786229844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747527) (lf 9371954907919625748556) (lf 7449747527) (lf 7449747527)) (node (lf 202317522370640) (lf 8781397866791225835556) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 117108525703317) (lf 918826688060915747) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 9371909845535072895004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 138000521805862) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563509310) (lf 1044936280431722552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 158336117121052) (lf 1008906378532118582) (lf 158336117121052) (lf 158336117121052)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 6510338081) (lf 140754334695542) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 1153049061244076102) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3342697) (lf 1155205) (lf 1155205)) (node (lf 7181017131) (lf 864785696656195628) (lf 7181017131) (lf 7181017131)) (node (lf 1035937878814244998) (lf 9371954894725486215220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638012073) (lf 1153029266813255702) (lf 15638012073) (lf 15638012073))) (node (node (lf 95118293049477) (lf 123155503644739) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 1130511268139532302) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 1153022670682914852) (lf 16443547861) (lf 16443547861))) (node (node (lf 1252047976952643590) (lf 819749701120606252) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 35737953558581) (lf 7527082322370501181480) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 138004682637422) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 1071965574777389126) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1107982274752593932) (lf 1892581) (lf 1892581)) (node (lf 3277113) (lf 8781713156148537688168) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 819754098428919860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 9371900852629469298742) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 135251742343200) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879440525) (lf 864780749122306076) (lf 11879440525) (lf 11879440525)) (node (lf 64325255864341) (lf 7379508363183486566428) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 17114783927) (lf 9002947946860493013028) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 106115288703129) (lf 7822320299542938452008) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 1130533261996294212) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 140753327489132) (lf 3260685) (lf 3260685))) (node (node (lf 56628540153895) (lf 954875276826345539) (lf 56628540153895) (lf 56628540153895)) (node (lf 11806208975238779568160) (lf 7379517380278345973806) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 7305649321597894688782) (lf 7315726437) (lf 7315726437)) (lf 3260741))) (node (node (node (lf 1646725) (lf 10939990083) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 918839887301017664) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9371954901322555981888) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 140750776483872) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 138005219033120) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999134952) (lf 1098975077242667046) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 85837127663781805736280076) (lf 963869287243235380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 7822203208151649861676) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1130538760359821392) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 7674737355146901635140) (lf 3178785) (lf 3178785))) (node (node (lf 8486322021408760414342) (lf 1144030862041055299) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231119024) (lf 7822338317239982850094) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 1107966880112705556) (lf 15906676901) (lf 15906676901)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1144037459110920259) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 8560027921910960783380) (lf 7986815079) (lf 7986815079))) (node (node (lf 1646745) (lf 94568939978796) (lf 1646745) (lf 1646745)) (node (lf 11142328850567594852390) (lf 918844285347528776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 7896161336625625464904) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1108013059601661984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7896107269240841109532) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1130511269615927332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753864818872) (lf 1153030367398641702) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 120956816359564) (lf 1144013272338382900) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564843) (lf 7379508371979579588652) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1130538761970434152) (lf 8523620447) (lf 8523620447)) (node (lf 3227941) (lf 1153035866970128452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 819747501359153192) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289221) (lf 7896107282434980642868) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1153052356423565332) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 109964250251336) (lf 10537246859) (lf 10537246859)) (node (lf 97318524526761) (lf 6420223628153316507676) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449665551) (lf 1130504670935449612) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 936845490522816548) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 963862690173468712) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 7379472340983537303592) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1130533259983028262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310388959) (lf 140749837828152) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1351843) (lf 900825489529700416) (lf 1351843) (lf 1351843)) (node (lf 499741) (lf 7896071249239915102252) (lf 499741) (lf 499741)) (node (lf 1153045214564942032) (lf 936825693675978764) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359023) (lf 1153055658313941062) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 1008900884732313644) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 9371810780636921724982) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 936838887815544864) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1130534357884059662) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260727) (lf 1153029267752779812) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271937331240) (lf 7527091329569755938856) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 1062963873080770640) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1153051256375050252) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 1153055660998295662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 963869286505037876) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8265042170506912530496) (lf 15638077641) (lf 15638077641)) (node (lf 1067481769849749676) (lf 140749836845088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1450125) (lf 900827138327379996) (lf 1450125) (lf 1450125)) (node (lf 101716973740181) (lf 9371756723147742019612) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433491) (lf 1130504671606538262) (lf 7852433491) (lf 7852433491)) (node (lf 9372058511608756486326) (lf 9076861023945032040484) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1144009973803499566) (lf 237595) (lf 237595)) (node (lf 12953526441) (lf 7896125290236420390952) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 140753998577782) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 1008918477656555596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452064) (lf 9371765740242601426990) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 9076536752677232869390) (lf 7315693637) (lf 7315693637)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122668064743462) (lf 783712107270357020) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 9002758786880050085908) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 95668451606574) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 1144024266716463176) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 9371909869724328706120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 1108016358136594464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 810740302842593320) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 7896125283639350624284) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151127) (lf 1130517866685792292) (lf 5839151127) (lf 5839151127)) (node (lf 208914994790460) (lf 9076861025044543668262) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12751913102) (lf 864791188510081078) (lf 12751913102) (lf 12751913102)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 140753326931995) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 1153051260133146692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 954855490180513832) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 7896125296833490157620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 1107967979624333334) (lf 7047274537) (lf 7047274537))) (node (node (lf 112710479093899) (lf 116559172534356) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 7895963154052764991516) (lf 11879702697) (lf 11879702697)) (node (lf 12322920488879407054862) (lf 1130533258238197772) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007157) (lf 1098975077108449316) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 1008913530189774888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 8264916056523206393896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 138001058758712) (lf 6510256201) (lf 6510256201)) (node (lf 9408965512754617893054) (lf 1071964475265761348) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 7822320301741961707564) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 7305649320498383061004) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375413) (lf 8781713142954398154832) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3342709) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 864786796167823406) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 8265042165009354391606) (lf 7047028807) (lf 7047028807)) (node (lf 893035) (lf 936839987327189024) (lf 893035) (lf 893035))) (node (node (lf 11745222795) (lf 783712101566103580) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1130504671472320532) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386258998) (lf 8781541981979301953572) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782161559) (lf 1008900880973791267) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 7379562412976084877352) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 1062977067220303976) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 963880277192015939) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 7379508373079091216430) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 6051207674188580175886) (lf 1990891) (lf 1990891)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 900819991233364022) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1062957271447273504) (lf 1957999) (lf 1957999))) (node (node (lf 114361021612172) (lf 954848888547205148) (lf 114361021612172) (lf 114361021612172)) (node (lf 101716973625493) (lf 7822239228152575868956) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 1130538756467507222) (lf 5704818709) (lf 5704818709)) (node (lf 17249001705) (lf 1153055656032239652) (lf 17249001705) (lf 17249001705))) (node (node (lf 18143888187405) (lf 878301994975412276) (lf 18143888187405) (lf 18143888187405)) (node (lf 516157) (lf 8265096200508301541416) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1130538759688732742) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8781587028970692018232) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 1144026463994478659) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 7896071250339426730030) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 140749300678670) (lf 6778560549) (lf 6778560549)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 900805697582202908) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1044931880506163220) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 98966247596084) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 1144026465739718732) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9371900864724097204300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 792724804888477732) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136283283) (lf 900812295390167080) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 8265096193911231774748) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130538757407031332) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 882806693846089784) (lf 2089087) (lf 2089087))) (node (node (lf 122058542596238) (lf 954870335600754742) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362575917) (lf 7527091331768779194412) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 140754334629998) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 8707800060372300988486) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 783720903363379244) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 8265096207105371308084) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 8781388851895389683734) (lf 15638257833) (lf 15638257833))) (node (node (lf 11611119757) (lf 117657945423939) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 6641602571436743295004) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 1130493675953225742) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 7674674287159932289060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309060) (lf 783720904101576748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 8264925063722461151272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189122443133000) (lf 138004279984232) (lf 189122443133000) (lf 189122443133000)) (node (lf 17248821441) (lf 936857585956028486) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1153011673955860492) (lf 827427) (lf 827427)) (node (lf 3424567) (lf 9076870055333542608976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3309943) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 963865987970154542) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047094345) (lf 9371864823832450269238) (lf 7047094345) (lf 7047094345)) (node (lf 893005) (lf 129754184122400) (lf 893005) (lf 893005))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438002440724053245970) (lf 1130531059751780372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 8560226089090658467876) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1144008871808360492) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 8265006128515753967656) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1071986465498316908) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 1144024264971190339) (lf 30239724216359) (lf 30239724216359)) (node (lf 2089151) (lf 8264952088618760306734) (lf 2089151) (lf 2089151)) (node (lf 1990819) (lf 792723703900438542) (lf 1990819) (lf 1990819)) (lf 3178821))) (node (node (node (lf 13490135175) (lf 3473791) (lf 13490135175) (lf 13490135175)) (node (lf 8707709976289488486540) (lf 1008906382290452534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 1044943972181000224) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460757) (lf 7379562406379015110684) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 138001863180320) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985273) (lf 1044931881714122790) (lf 17248985273) (lf 17248985273))) (node (node (lf 51129237020685) (lf 900827139937992756) (lf 51129237020685) (lf 51129237020685)) (node (lf 516123) (lf 7084333445201925619756) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 1071971067906097179) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 1153051259327840312) (lf 3473693) (lf 3473693))) (node (node (lf 6715398561535624495238) (lf 1008922871206674499) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9445602264933595545776) (lf 7896107279136445759534) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241445) (lf 1153051256509267982) (lf 15638241445) (lf 15638241445)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1008892088639291420) (lf 15637749927) (lf 15637749927)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8707691946493453205524) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 105563317362752) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781442908838841073806) (lf 1008923974476496982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436399631) (lf 9371909876321398472788) (lf 5436399631) (lf 5436399631)) (node (lf 202317522337872) (lf 1153012775078117412) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 99516071190661) (lf 918826693899681832) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 9371954881531346681884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 1130511269750145062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884026638398) (lf 1062950678941237304) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 158336117375009) (lf 1008913531129298998) (lf 158336117375009) (lf 158336117375009)) (node (lf 4094074909) (lf 9371765739143089799212) (lf 4094074909) (lf 4094074909)) (node (lf 6510223393) (lf 6051171644292049518604) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 8781713137456840015942) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 3154468875) (lf 900814493675225132) (lf 3154468875) (lf 3154468875)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1153030366324899862) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 123158389784672) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 1130512367651176462) (lf 663625) (lf 663625)) (node (lf 16443547829) (lf 7305793448880598712356) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238822162438) (lf 864785697394393132) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772813353) (lf 7822230227550390878248) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 138005085290612) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 1098987172541661254) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 1144019869408149568) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 7896161321232462676012) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 140749300662284) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 9076861061328427384936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 11068532865973856010252) (lf 864790094702706740) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012103) (lf 9371954895824997842998) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 17181311008) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026924173) (lf 864776894858919964) (lf 14026924173) (lf 14026924173)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1130538756333289492) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 9076734923155465437220) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 954858789453594670) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 7896107275837910876200) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 1099009162774216814) (lf 3162383) (lf 3162383))) (node (node (lf 30239724199943) (lf 954875284275494988) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 7527091332868290822190) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 7674584203072756809742) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 11342651525) (lf 89620667891740) (lf 11342651525) (lf 11342651525)) (node (lf 25841409253391) (lf 954868684320047168) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 1044949469739221024) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8265006121918684200988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 17180131355) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153056760913526968) (lf 1107982276497424422) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85837127663780156267462668) (lf 963869282075697204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 7895990184446622285868) (lf 1548467) (lf 1548467)) (node (lf 1008927826794610844) (lf 140754334384208) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211553) (lf 8560181070686570725444) (lf 3211553) (lf 3211553))) (node (node (lf 8486322024707295297670) (lf 1144030866671910996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 7896125293534955274286) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547845) (lf 6125057704176870785044) (lf 16443547845) (lf 16443547845)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 1144037463741677664) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 9371900848231422787630) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8707601874500905631764) (lf 7047274567) (lf 7047274567))) (node (node (lf 1646761) (lf 94568201084972) (lf 1646761) (lf 1646761)) (node (lf 11142328842320922066958) (lf 954873082366558280) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1071986461069115424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981046450943836164) (lf 878296496611885096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 8265042150715703230492) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 891802890870751259) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 8707800042780114944038) (lf 2089211) (lf 2089211))) (node (node (lf 120958896808084) (lf 1144013269854871604) (lf 120958896808084) (lf 120958896808084)) (node (lf 2056383) (lf 7527082324569524437036) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 140754334580840) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 1153049061109858372) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 864783497632940072) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 9076897043945958047764) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 112161126023244) (lf 11610988683) (lf 11610988683)) (node (lf 106114751783085) (lf 6715371533333206204444) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054918) (lf 1130512367516958732) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880275) (lf 1044931881579905060) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 963862685005930536) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 7527046293573482151976) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 1130537658029604902) (lf 6510272597) (lf 6510272597)) (node (lf 140204310388927) (lf 891820490170613828) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368227) (lf 900825483422752832) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1062926485121400844) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408175) (lf 8707908152260916215888) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 1144008873553674284) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7527172402059630149686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1107975676205760544) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 878294296783290396) (lf 3154239495) (lf 3154239495)) (node (lf 12282388627) (lf 6641611578635998052380) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 140754333843470) (lf 123709085556937) (lf 123709085556937)) (node (lf 65428660084791) (lf 7674737337554715590692) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10268893319) (lf 954857684640227372) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271937314856) (lf 7822239234749645635624) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1071971072335528016) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 954873077803057219) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581247) (lf 9371954890327439704108) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9076870017950147264524) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 1008905282778824756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 9371846814931498893376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833036972) (lf 891820483057057824) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1712269) (lf 918823944650850332) (lf 1712269) (lf 1712269)) (node (lf 99517816152213) (lf 7084369465202851627036) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158293) (lf 1130511268676403222) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001717) (lf 1153051257985663012) (lf 17249001717) (lf 17249001717))) (node (node (lf 221203) (lf 1144009971319988270) (lf 221203) (lf 221203)) (node (lf 12953526425) (lf 8265060171711282511912) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 1130533262130511942) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 8560172056890246201400) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 1008918473160097859) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 7379562416274619760686) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 1153011674090078222) (lf 7315693605) (lf 7315693605)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 810733705034629148) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 828759098391986196) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 95667712712750) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 954875281389813836) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 9371954905720602493000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 140753461166112) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108257235091) (lf 878300894658461736) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 8265060165114212745244) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667591) (lf 1130533259848810532) (lf 7986667591) (lf 7986667591)) (node (lf 208914994659388) (lf 1153051258119880742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14899396750) (lf 900819985864613942) (lf 14899396750) (lf 14899396750)) (node (lf 1126004373065187498) (lf 9371756731943835041836) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114603743) (lf 140754334613612) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 1153052359644790852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 963862689435271208) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 792723704437309462) (lf 7047028777) (lf 7047028777))) (node (node (lf 10537246853) (lf 116558433779779) (lf 10537246853) (lf 10537246853)) (node (lf 12953460911) (lf 8264898035527627112476) (lf 12953460911) (lf 12953460911)) (node (lf 12322920488879407022094) (lf 1130534357749841932) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7852679221) (lf 1107982276363206692) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230220957885309074) (lf 1144006675268616232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 9371720700947792756776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634376) (lf 138001864065092) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249067233) (lf 1098986073030033476) (lf 17249067233) (lf 17249067233))) (node (node (lf 29140078370853) (lf 954868685058244672) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 7896107278036934131756) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 7674584201973245181964) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391797) (lf 9003074071839315427408) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3162487) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 900815593186852910) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 9371846809433940754486) (lf 5436416069) (lf 5436416069)) (node (lf 7315742765) (lf 1107976775717404704) (lf 7315742765) (lf 7315742765))) (node (node (lf 1171591) (lf 878297595318222876) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 7527055294175667142684) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 1130511268542185492) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798700558169410289718) (lf 9002902910864219226148) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 7527136365566029725736) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1071984266475061352) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 7527082325669036064814) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 738668406630514702) (lf 1925315) (lf 1925315)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 918834389742878774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 909419) (lf 1098986069003108384) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 954870333855924252) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 140754333909014) (lf 7852433429) (lf 7852433429)) (node (lf 17249001657) (lf 828759099599945766) (lf 17249001657) (lf 17249001657))) (node (node (lf 33537319477261) (lf 864790088797028387) (lf 33537319477261) (lf 33537319477261)) (node (lf 499755) (lf 9371954888128416448552) (lf 499755) (lf 499755)) (node (lf 761885) (lf 140754334302278) (lf 761885) (lf 761885)) (node (lf 3326231) (lf 1153035866164822072) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 1144026468625399884) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197728433) (lf 8265006131814288850990) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906709733) (lf 1153022669206519822) (lf 15906709733) (lf 15906709733)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 918820096091717660) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 7379562419573154644020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1062946279015677972) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 100066498117686) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384938639) (lf 963886878691082324) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 8265105227498765598796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 7305658340891777351716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 86321931657349) (lf 900812289283219496) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 9371900838335818137628) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 140754334023716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 891813893100847160) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53330676293661) (lf 963877534855512118) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575901) (lf 7822239236948668891180) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 1130538762775740532) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 8781587036667273412678) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 810742501127651372) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 9371900851529957670964) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1153011674626949142) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758603405) (lf 117660831645782) (lf 13758603405) (lf 13758603405)) (node (lf 12953460905) (lf 6715389547731715719196) (lf 12953460905) (lf 12953460905)) (node (lf 6510223437) (lf 138000521609230) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 783720897659125804) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 6715425583125804515368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189122443116616) (lf 138004548419692) (lf 189122443116616) (lf 189122443116616)) (node (lf 141304291655872) (lf 1044943977013116998) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 7896125292435443646508) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 882802293383659532) (lf 942183) (lf 942183)) (node (lf 3178809) (lf 1153052360450097232) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3342711) (lf 2617434119) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 1008901984243941422) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512069) (lf 7896161326730020814902) (lf 13490512069) (lf 13490512069)) (node (lf 892973) (lf 130853695766560) (lf 892973) (lf 892973))) (node (node (lf 11745222791) (lf 819740898585133084) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 9371729701549977747484) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1130533258775068692) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 8707800041680603316260) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429905047) (lf 864786796906020910) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 9371810772940340330536) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 1099008063262589036) (lf 3195149) (lf 3195149))) (node (node (lf 56628003282983) (lf 1144024269602144328) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581121) (lf 9371756733043346669614) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 6789140487533087719438) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 1253509) (lf 3506559) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1144014371111813174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8265105220901695832128) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 1098987168514752544) (lf 909359) (lf 909359))) (node (node (lf 5570224147) (lf 1008892084880695324) (lf 5570224147) (lf 5570224147)) (node (lf 134702322458773) (lf 7527136358968959959068) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 138004279394336) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443580601) (lf 1062946280223637542) (lf 16443580601) (lf 16443580601))) (node (node (lf 85835946946058649289785356) (lf 918833290969448500) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 417835) (lf 7379481350381815316524) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130534362313244752) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 1153052358839484472) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 8265042160611307880494) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 96766955618324) (lf 16443613413) (lf 16443613413)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 1144000077460652060) (lf 101716705222821) (lf 101716705222821)) (node (lf 112713432342661) (lf 8265006135112823734324) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 107215269855296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651726) (lf 1144031963297857622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6376005647) (lf 9371954912317672259668) (lf 6376005647) (lf 6376005647)) (node (lf 7986913395) (lf 828759099465728036) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235077) (lf 918841537642201128) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 6641602578033813061672) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 1130512369261789222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884494345342271550) (lf 1071957878195994680) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1335331) (lf 1144014371850010678) (lf 1335331) (lf 1335331)) (node (lf 499765) (lf 7379562415175108132908) (lf 499765) (lf 499765)) (node (lf 12986944728738600452128) (lf 792714907673067532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391789) (lf 9076861042636729712710) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 918828892184739884) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 7527136373262611120182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 9076861016248450646038) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 139648916717694) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 7822194192156302082076) (lf 7717969971) (lf 7717969971)) (node (lf 794705) (lf 1130517865209397262) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 7674728330355460833316) (lf 16443416757) (lf 16443416757))) (node (node (lf 1252047979033059334) (lf 864785690951942188) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 35737953558569) (lf 8264952085320225423400) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 135251742343195) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 1107994371796418630) (lf 3219847) (lf 3219847))) (node (node (lf 95119098552453) (lf 1144019866924638272) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341879) (lf 8265096202707324796972) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 8781478918390379118604) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 9076870070726705397868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 900818891721736244) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 7527172407557188288576) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 882806686598234144) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1450127) (lf 878307490923020316) (lf 1450127) (lf 1450127)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 140754333892628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 1153035864822644772) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 963865983540813870) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 8265042157312772997160) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 1108016362028974190) (lf 3211535) (lf 3211535))) (node (node (lf 56628540203047) (lf 963882481382768716) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568160) (lf 7822239238048180518958) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 13490135173) (lf 85772108062748) (lf 13490135173) (lf 13490135173)) (node (lf 34637770711055) (lf 963875883574804544) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 7896125307828606435400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485231) (lf 1062963868517138464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1144003926019784732) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 9371810766343270563868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 96768029392923) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999134904) (lf 140749300875302) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 103914386137229) (lf 1008905283517022260) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 8264925065921484406828) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 1153030369411907652) (lf 3244321) (lf 3244321))) (node (node (lf 1384489) (lf 1008923970718318659) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 792723704303091732) (lf 16443547813) (lf 16443547813)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p30790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43228a0c1a3227d1e46064879110a21d8289fc60900ae079289ec793227720f43b6430380d210ea17fc30306fa0bfa825c06f209544e60a585950a4144de08d857909fd44d60d28045039144ce19e834114d544c607c812aa25f15c42d3466b804202b47f946678cd616f4333512d8ae6125a895c2592253219c3d0c8450f41449e2a78192a24b181c31851239dbe1b9c76d51218dce3b7a88fc2370511447630081d0a2370a24430c86110c61e9a88cc37b222f16440c941fd879a0f440fe51158aea43da889c6571fb944461e5832ca21f16ec2de8684a21317e4245866a9fc73f8c144479fa2121e7a0dbc1a10062094c0db510d81f204c2885c19301f2023c0154f439e8a3d1c3478f42a1b70de486d885ea213218c43840ff81fe156287cc11321f1441e31281fca20b1cd42d650b3878a42ca881c6772161440633a90b0a1ff0f1c1f945af86ca0fea2d6c5af0a8a16b287ec8790f8b0de43e987c4a1f70c6c3dac87310b21ed287cc579030d43de2c885a6a1eb1f8c879c85d108d0b96172812aa1e306a4120802aa1df0c2c0f250ed878a0fca875c27b0d0d43a600e85d6a1cf100402d843290931e1c41e8848a1cb069c31085d6a1c71a2c41950e1847e0a6286fcd4f05ae336a401c86510b2200a86ec04108551a9e2eb87090d4e156286dc86f0f7943660d0903f0375435e1dc83dca1ab0e64386441787fe105a729c85b0fc139267208e5304063922869c30b168543460d081b6a19f0e7c38646a58e121a92866c3ff0bbe114420b50cb8d0e08fc1c746a58d4a1562864c2d70bc200d40dc50c78bbe114c31850c586861e3442d87b6a18703e409650c183220f541e8868888ff11ac2af847ea17f16540ca50bd8b2e0f543954fef879a3fba85dc577083a123a852c3b9214942e61d1865d0e2142de2cf83e1216b20a441587cea15f163c85750b3847e0a9c14f50b18ad619547ee50af8e0e1ccc1e4872aa15b15140c9473f82ca13bc0bc4135897e19cc7db412f825e004c09a43fd8016001423b809c85df069401f85ff05de08940e743fb87fa0dec1fd473d801a1cfc39e46458c8a11c2427c06d109d41fe2cf871d1fb2208a80bc2a7202d0026004800120fd213e204851b0c4610fa1e9c3d30e591eee0d38323043607ea27bc5e1036d13d627a84f70ab11d0e0d3861b042e07e239dc7b70f761cec3a1884f106e42ae36785b30c6142060048001210142a635f8700a14f0b0419750a587320f82851c7830f71428642d88328ecb1d0c4078532800f001c00087650685427e07c8158a13b0e547e8472d8e0e1cb284dc83d0f7542661328664a12f101c0d2804d0055425626b85588ecb04243b287b8a127138429944898bf212242165091a11a18c281cc007000240e23b2c85d0ec9423e6628558a11b1e0c41a508b8c020134214508990421f7281cc109207214ca3c1c85d0f05421e22c878b8c3241da3a3c7470f15421640981070ed31d1c3b45083812e00aa840c5df0c6240dc20c507f8a6640ec20c507d907a203a83dc5590702062a83cc409087141de204843aa0df10248374fe78b0a19cc257871d0ff73f9c3fd50758c821a0a839c7f510bd41c638381fd0c421894396506f8c4e10ea836c62503f541ae0d381fca0d3131c2d350678aea1dda832c3b107c9418e092811300554186087811f00550f962bc83e4a0bf15dc27e505d881210fa82dd0470b3d41662048627087d415e0d3862703f941563ec875990a21d62829c36506ce28ca828c79d0feb21bc3fa504f8fb61d9e41e8766a07340e43b2504d90ba1f5a825c62703f51d363a687faa093218c3cf50479fb620923a5c74b100d41163da88590ff1410e2bd90418756062281fc7dd10421e2281ec3a9201d40ee3eb903990ba202a060c57b01813f4e2dc8fd30fa940de3eb885d106940d681490338c82198a1b1c2ab06c540c6436869aa05f1ec442c8864a05b1874341502b8b8e173434150298b7616f434150278e9e21a2812c0990c96403a811c67320321a74436c86d10de20fa810c6732039407e09484250a0940767fd865710ce1a6c421c74d10853fee1d08ffaa0373f6442f50198b1619cc38b501787520fca1b1c36307e540561ad8fd4a02702f40c45011835206ac1c7500ba0160f7a807c23f04e940360628192a0173f3438e4fd18ce63f42804c78d10b61f52803c74907bd40163e5877390c61dca801c74907b903fe07f81908f5f218c3d75001881610342ac4fff82061ab427f4ffd8cae09627fdc56f0cae1c427fcc2c11fef08fc1d6838e8ea705942b781788e933f6c3e5453b8746195c34d883f10821d4c3a487f510c21c4429c853a9feb0ebc08c81869fe706240c283af02613fc62b7870e9fdf05240c84fed8bfa10aa345c85b0f191a2634485c50d153fae3e483dc9fd321e43e8c3dd0ea31d443e847ab8ea21eaa417c73b105e16e27f1cfe30e393f9e42288749fcb0a247f1c8750f5321143d447a590de1e927f0c0f900553f7e26b84fe9fbb1a6c38888411fb7218c4304fd990de21b27ebc86d10ea1d4c3a6885f0ff61c4429dc53b09590d661ac8fd5874e0fca7e9c85b105d3f461dd858b0e3a3f3e1f08fcd90da21bc3e440c181821dde1d881888e9f1d3c3bb4fcb897e3f262c1859e87cb046c0c343e387ca0db41f14fc782ca158c1cb819702f1) (ReplayFast.packedGroup 6 0x10cc3f3883d0eda04fc1338ede84d308240278ec7089a04ec01e86070802017c07c872708661f8442d88090a6613848618131069e427c2ca8ea501ca3b7c7f986ef0a8e1472104c00b009e3b1c226860708023ad410282091c6614448c4917e84133ad4763804f089a002c102813b007a181c02f80f91d4a03dc42d8833218e46648ac8ebf1db63b5c203826909f212247f990c281ef068c200878d0fc2079421983050a0e0562005ce9900c2013c763844d027600f43158d0b00160ce410c832501163b74233850f22da101c3f087e710b620f4404876d0a6614d42ae87e51c66148c5178ea50412037c3cd8ddd1c8a21142cd9143103603dc25185428fcb069c19180f9213e07d4015859501961b2e1e88192801701840d3804f1d8e113409d860708021b2c719851108661f9c41e876d1d4a085406f8ddd001609ec8d246cb80c200f4027862b01f23a9410a808b20da119c38080e5080e17f427c90c3085a15ec7f9442b82da027209dcec70276380c2158edd0b671bbc76f442b809e1134287916d0fc2216c40487e482773b1c2158e992246013c75a8205089a380c09d85b31db60bfc16d8085167116ce027844d040a45a48908edc88573b1c891804f1d6a113470186070802069c03085b31c6603c4288914508663b743f087e70c4a216c41e88090eda14cc09e84e109de13b41828edb1d7e07ec2fe84070082022421545b380c23b1c891804f089a380c2d981ff20da3b74287916d0fc2216c404853309c213bc2768edb1d7e17f42038041010a10aa2d9c061034e013c2268607235241b476e850f22da1fa43f0882110b620e442a88090c62456429a85b30bb23b5c2cc8edf0d961b3c38a83050e6e07ec0fa83c50b8a405c3315123809e113475a91ad1d3208148b48edd0276448475a8e031db60bfc16d8a228277013c2268eb5235a3a6410291691dba18ac119813b10b620cc8cc91228277068c027860708021e343f081e503c610cc182827b0a0e04ec06f8ddc827703142528ed90276455a8d6c04f089a380c3038401034e01848d68edd0c4a46c4719851108661f9c41e876d027a0c148d481faa363380c8d68edd00c246a483651af806e431c81b9146a35b013c226850f22da1f8c3f0885d10b61d5c404853309c213bc2768edb1d7e17f42038041085a11cc7228ea501ca037c6d78ddd005e05b4046809ca0ff161483f51ab840a1844871d0e30c6141b60d3832b20d945162009144a353085475251a78a2604fc3b787c70ce6215c36651a583ea467e182813e8cd715ec3354325834e0c923f2c7e5233d451e1ff85df228d442639b8ede9a1b0f541c7481988022062003cd0d09c2001c16d84f51db509a61349108a3470ffc20c51a1834607928bfc1a30c1245fa883c06b034e0cac88350ab8c12068c0f287970f8e20ec42b90aaa33b069c8ce519f9db61bd476f48198a2210ca403c543100e216440c519d8646412a8cdc0910ab146662ee9124864b189419251978be618f209ec0f102791b460b086d0a32b110483b451b881201b428d843c9dab15dc27f47bd8c32464a027c7bd1daa1864027844123271024031843aa323185431e5153845e18f23decec7009e110476a84451d7e17cc752822f01be377431e861522a51d7642d875c8da300f4045450590de1ef41bc404f8a0a018c76a85050da2013a3f2c4ef0a65013e7638401009e3ad402f80611c663a6418486130fc917362e68686a28b14541869144a31f0f1c0c645059daa14148bec4090c32117421d516b834e412a877c15b0115141676a86d121dd140628085470a09204627680370a66202c408885d10421f5c42a84190b661b3a877d0ef1d8d45a602d917ca1df3ad48b48e9922d6184c02d850f061643bc8b65169834e087430d81f922d23a92877c7e910422154367869f21dd46361d4826ea2a303c4276813d0a661dbc3e388128fcb144421987e7107a1db409f47618dc2148a393c5070a1e45440ac4107806603c4276816d020d04ee39387250325002e02a84010a2210cc09d87e5001621443b080c8a317101c2155189a2ba10ca8c3c579030946162de8686a307154c2a7851ca3030eac0c1476b8faa16d642d876a8b6316d42d8917f86120792245c407008e122a8bed16d22ba18460d18610a2e30c2c18491711db93f4e3eb84ed10ba202c29b463f8c7e3f4a3a1c28f0e8545ee18f838ea2bb45743f4448b891610a28bcc507087d45de0d381faa2eb1b8421f4005800a04f2877cedb0de63b7a308c61121dd0c9619281faa2e71904343509f82ba427a8b8c51b1c651b4637c8ede8d9b1b442db86cca2d345a41478ed9094a37728b7c1a30c2607923ddc61b0f7545ae8b58edca2db1004307850f086545ae3768edea2d30a443a151679d4a0a440fc516587aa458e2cb819084cf0c543778edc84bf099c12f838ea2c341343f1515f85e204c28aec8210f29456e2a7848ca2b3176c31851578c3a1b942e6868ca2ab394c4195153894a3b628a8c3271db9453e0d186090b7143761ff85e909d61062292c40908ae4372291c5230a9a14928a6c06f20dd452e26b85208d471a8c2fe85d6a28f13b420c5145a28a451c09e4fed880e3fb28a4c315228104ee20084330276451e89d87e6a28b183c28a8432866b188c031843c86670ccc1c18334a287014409d50c98342)) (q (ReplayFast.packedGroup 6 0x16e22a1c81f0a851d1640d85428e8720542a14741903a150a39dc8170a85135640084d486f31f041bc47398f7e0de2006c74100191cae39c800c8e531d1400646cd80b645ba19ac40906690c0e20483028bcf069488e41b78bce06da322c40b0c891b1e10390c88cdf0f1c8564649878a405a125c1a9049514c638387288a371c1c39541f9834e07e20fbc1a703ed11c6205847083a306940e841cf834a073a0e5c1a5039507360d281cc83eb069c0fa4427880e109a216c4070859137e3858648887b102421e42cb83560b2a21fc40d09bd07260d281c888770e947f84429880e10a221cc6230a350f9e03587ba87a7019c3a143458e0e42f20fec407211507ee02a805b1ba50796243842880170e241c2832e800f001c763800b00aa0792040c02b0b9207e2027c1410055001e04081fb00be41bc040840903f6017c74c843b0c3e3b640038eb507a6013c0f2413b81f20f9a027c1fb02be013c30481a300be014c14081e30f2e1f1c41d90c71d7e0104045822b1d49001e0fd808100be013c74c86090c560ce4102834500a637740fe83451d32020420481fb00be10e48b8804f040a04ec0fd815b1c060204204805f0872051421d85bb0b9614640208525085200ac2378006868b3a64040840903f6017c21c9171009e081421d85bb0a0e213c76e861121561e5c3c684530f8e216c75f881310ae1edc29286cd068a138438a83d70a623b7c20cc5990e6d0f4e0fd815f00be013c0ff808b0da2010401d8e031d7e36bc2768e4508a605b45439187142907f60fe8041007a3afc701827988a646ba0fec08b01be08ca09dcebf08a609e2040c1fb02763a643378eb503fa056c07c803d0c4e020402784571d7e177c220840900be213c21f8edd0a0e18141e986310e7620dc1a1883d059a203c849813087a704ec74c862703fa07ec02f8409007a069c07c802b109e10fc28c876d03fe10640fc8ea5048a0f4c07282af012e15242d391088cdf08648ce4419834e07ec02f81ff22cd07f609d8e990c4e013c22b8ebf088210240fd805f1c0613b43f287d710ba202c685413b809e182404084571d7e177c22081fb04f2213c76e81fd007a03e409d80531bba1064283800909c213ac0988edb059a0bc475a82050e760d0a20cc1fb01f200f4204805f087e172c1f3c0cb005504ee0fd884f1dba09e402786090346177c8d58eb51d4a037c0728ddd1b5e023401983e70a0e10643ee88210f2a21540f386cd04f60a0438a813a883307ec07c803d009e177c1ff841887cf013c30481a3081207ec02f843f0c3e3b64140879103cd07f602786090346020422b8ebf0882380c3f287dd10421e540fe81e700a607920fec40903f6017c04084571d7e11041ff884f1dba013c3048e031022141c21f861f1db20a040f2c76f1bb9076630481a321c60792040c04f08ae3afc220840903f6017c18281d91d32069c313916b20ae07fc040884f087e3b7428c8605235e380c07c802b03fa03540c941d988ae3afc22081fb009e18244278edd06163ad413c83e703b242048d784e109d6380c76d803d01f2457a1f3c44108ae3afc02781fb109e3b7413c830b1d6a182418285df00be1dbc3378e03007a03e484f85070a320f9c3188837107a203c29984e109d642821f3c3051bba0c2c75a804f0bbe07fc0ea8ea501ca064c6d783e707a20f54046836b14b2032416682f10d8a1d7c76d885d09d6211c35a466f83f6213c76e844108ae3afc02785df07fe102402f84ed0fca1f743eb882110ba20c440585330a0e1b1c21f914f0c3e19bc76c476f81be3a9213cc04f0c1207ec0ad815f1c063ad410291ae83f707ec719827900a2377402c8ec70c4e1db6752828f80c2069c10a828f03f109e63b681fb00c2002c76b8627232909ce139837f04f11db6719876d00a237740fd8219034e018402c8ec70c4e1dbc0fc476d9c6607ec1348edd0a2608640d3800b20960c14030862703f209ec7fc8ddd1d4a03946d7808d027e03243b6883d0ec53fe60fd876f851e3a922d9c45720ed07ee7fc8e331d32015c0278609034616cc76e8513027e1db43b7883d0f8e1e4c42b81e703f61b327fcce331d320c5476e85b38b663fe2890d0dd207614da20cc41921ba1384850d15f1db5128e2a183790946207209ec057034604f489e913ea0db188c83b4ff99c663a6402b800b009e3ad476b8205061211048a08793107a1db409f84091ff13b5e719800b0812013c75a8ed71d32068c3048205061244fc3cb87c7102620ec86386311d7e176422b852509c214cc7fcc5070a260cd476e4ed79d4a069c005862700c608540fc82911db2412c1828e331dae469c76e4ed7834e002c3138063042a412c20491749a1745e429947e5806e451a3f0c0630f87187c83b40f78c0e03dc8509124891717e4245472787963fe2251c82b0f8512263108682864b0b34098426980c2086419242678f8e1e5a0fdc27b0e2a19f409dc6891db1002e09d804f1d8e181c200844d001605840ad8eb51c66144421987e910421e540fd8e99041308148bf41fb9d4a01840d3804f1d8e181c200844d0276002c0ad8e330a2210cc3f3883d0eda08541048625233e07ea104c04f1d8e113409d800b02b638cc2888607080210cc3f3883d0eda058475a8edd061a04fa005c00b009e3b1c2268607080208241348e330a22) (ReplayFast.packedGroup 6 0x377482e86230c3e3ba476187e51d710c36186851314e539161ea8e338b2e064a702d03b0825380e250905d0c3e3a6a6fec08700593776250905d0c3e3b826d8d04d106a431a6d7c4a120ba187c7614dab822a0402685c5dd0c61211e01988469917127400341078bd2468a016c82b020e00b400384bf10b22a2a580c0410be610a2437c49d1d2d217630486131d91216e0c683cd07a207d23f8c3ab030d041e40d81071bb600b46e6851110b620ac0038dcf0b3a322c2d6881701061fc242dc81b105600b400381071b9a21746ef4853886621463f3907d0a69041e40d8107000e0394429483b85860402408c6f709fd1ff64088e9e8fd315ec0c2410790a200b400387e9020e36746ec8dcd10b6376c02c85110ffa377c00387e91bb2367423b8c7f1b9e21bc2ce85ef225a322a3fec0330c0e211c8b084328fe713f42a9848e820f001c0838721005a2114076818f0b2e20ea3aec54f0b4d067610a8061101d041e40d800710a200b43f98107007a058424e80511d7a3b246d68e43109e1ff47598033108e02343ea87d90eba1a2c3ac875f0192082404f819d04f63a5c12683d71d46085415c4107800e00b4428881b0fe6127475e8ec91b5a390c7008033108e413c08348638a22144c76847f3893a38c23f7c309040a020c5a147e58bbe1f923f4c7f300c61fa43f74851805a2144415800710c6377c2f9886f8e42376c00380ed0f8e205a431cdcd10b621766ed80590a22181c21987e720fa14d42ce8dce90b737340318335087a37946e983150a26312c1ab833290a321442f980070e42127442287c71d45215621484270bfa13fa428c81b005a21440b0885510b316440c748579b5a390c0b68e0090ab001c4158041093a36b442788550ffa06142bd8c8090ab36b4721884f1c0205b45834851800e206c4288061010603b4407884490a712747514851808200b40b184f9000e206c415849d1c623b247598e971d9e014418482050bba0762427c59d1c852116250849d1d9913e627c8fec9037018c83c472180c61fa2251c5970329110e24e8ec884ff11bc04b41739a121562016c721007600b407640f388ee105a016c173109e017c390801302b20f34079802d0fd200f401d80070326164440d849d1b9d05ce4278721002603cc016803d0076001c0b980ec82eb17bc31e417380be05641e687e90326390c2c8881a81e7017c01687e90e4201043f98006805b1c84020801300be001c422844308a2213c0ac83cd005a03cc6ed8817101e3752079c49d09423b344078ea2805b00f401d8041005a001c0798d9d1bb2372c23b81931b9e15142a7816d030a123c58040f3893a126424f8ec91a0e36b475e8e011d2e02341ff88470346014c3ea87d90e561d743ac80f501e60ff4064817502e609f413f84a2909f01dc390444380be110a422c0790e41114602f9078888741e42218ec908a23af23f7c455089e3b02390c05f20f21c8400387ef108a022a3f7c05f000e1c8442790790fdd21160af8844909f017c83c822b108b375c24e8eb28e43001c3908844908f11dc866484580be41e46e78831893a390a221c44b08863b0217ac2f509f51ff6239847708f23af476585f908511c8602f90790e421fba3f8c6150c7a1cbc81447ef9062001a390c05f20f21c84045815b0fde001c07287f1103616b440e86f30e5e1ff440b883ba0521f1a3fec33905fe38046d687fd1d9d206e40d8817093a1f1c6e585f30be216746ec850109da321a40dcddb1c0236b4250859d02da3b3458387c7230e17c464384ef1d9d1fc683c80070fe2203c40d47f1800e21143f8849d1ba6377c6ce8dcb040a05b441d47f1908a1fc48c381850af6109c24e8dd31bbe372c6ec8613040a09e2422ce971d9238046d682050b3a05b45af883b903a2aa23f7c0070fde112475147ef8fde1fcc2f987c710351c8602f80070e42085441d483d814a00aa390c721000e017c41dd07910633a8c24e8dd4905712f4003482990e23f6c7fd481581f205641e6911690271cd41fd472183fe017c40a8083055a204c0038817093a1a246e991690b3a379454587210b59204e83c800710261a24003859d1516208639785ac903f1a54765481d8aea061240dc813102f127424d8de0902b08bc02f90790fde001a409cddb09423b32408cea7040a3a52407c291100318840fc47fd82da0b6c56d47f3889e112475e47f18b3a1fbc5af8b070fe20814702816d1b611fc66fe816d1b551d9e3b3800c8fdf11542248ec8887b189c21e47e98c3210f239fc5630e7d1f9630491aa8fbb12fc7f347d7834e41c23e9c3a31ff9079620381e48f8f18548a945b180ae16c2351c4070d450b9607d82e489ef068427b447f896e11fa3e0c577203d05e60b281788f7f15ec80941b5834206d20ddc1a1037506e60d081b882f705940bd417d82ca05f20bbc16502ed104e1ff8412882b0ffc20a441b87fe106a0f3c1a303cd10ce200843283c7068c0f141e1834607823ddc4530fc91de63e987788e8320ac3a047b3905620a23d8c82b0ff91e6e41587f289ab208426a472990421ca23ccc8210fd11e5e42287f08f2b21143cd479190b21ec23c6c8590f311cee431873a8e73218c39c478190c61fba3a1c86f0e851dfe43787b28edf20f4429476d907a1e023afc8510efd1d5e42e87568e57216c39545b99062))) (q (q (ReplayFast.packedGroup 6 0x218e125838e8c8f191c125485d809a462a22fc5f308be079227cc04b09f1079602381e4844f089c2fa885785da073a427c2d9109d214e036878a90a317b420b44598c321162427c5eb037103ce2f680f289bf11b426f484585820cc2418d0a30685207e30681e2903b0ccc1848b4288b3116418148198c3218f240bc0610115205602b830923411f1601c84470f8a06e2406c2c107960cc2400c5bb20ed1fbe1d6900e8fcf02e41894145828a04023efc05f02be022a3adc229007e01843ad47db8bea07323e2c783106a44923ddc0390bda1dac16b876d8fbe1d1c0dc417182e23d623b5c4ed23451d6e30d85f5093f45dc0fc81cf0e4e073224cc601039d110e1d483f3070a09d220ad0fd0e310ff630081cc82e303ac06f8df31f6212642218e2101be37cc07580e51f623a246e1816d0b3a12747cf83fd02e21d6c3b6819a82e3110c71080e51b8600bc06f8df3011a3a240b680eb1f62105424f8171013a3e2c239804103fa2c042138ee51f7a461c1018aa88ecb098c0e6476383f614443afc7650fcd105624f84431c4207fc117822b04423ef47b98ee50c121b1c84684148e5700fc0e445378c1214d636385e12121127e24f844108aa11247de87bd1f3d110e06f8df3007a110c71f815b0a6a3e7c075849d1f6114d602f80df1be603ac0728fb11b860ff404581ff045e08541158221056e3ef47868f731dca115402986090bc200c420a8a7903b220d419d850d8f0606e21fecfb101be37cc220845708ba3ef41fe84988887110c24fc0eb1f61110e2218fbd01be37cc24e8f9f092f018c8be444381be37cc22a8443093a3e7a221c4970966037c6f9844309333c340ce84a11f7d110e031844308ae0ff2221c1d3026e00f4368808b08863dca24bc137042a08ac04180871e1a0ccc7b9830914d912461e6838e88870ccc3f7442b82320ebc2bd8186882b088477285e10c610ff67d88f8b07fa3d642ef86090c6220d4826884701ca370a192c039234606e4270832487fb07fc10182051eb23b947b9803f1d123ad471082ed01ca037c0e48dc31be60934019808d08ee211c82a809e862712442a48496852f0a5c310906a861f0a5c40042e5879a0cc20fdc059103100360fd82e51bb600340038817033a3752186c62503f10bae12385d683f7322c0fd428d8b8a19820fdc00d00c207ec003800d051a0184407884505cb00340309058851b018410a81fba0b23a8a016c3c707f10036016800d1ba905be35f84fa805b322c016413f8c2a45ca016c00d000e3a8c03184a120ba187c755400d805a003422e813f1ba6376c0fd8613005a11746ed8441000e373c1728dcd0a220a340b7843285cb001c0168dcf0b3a118c6ec845d1bb6110417280e51b3a00cc23b805f05d613842768dcb007a205407c812d117222f4549866b00550bae29b903b08290b960ad8dcb006e13b429b880b1012413472990dd22da378c3748de4827f00b4006845d027e322c74b413f991604fa146c59d0a6905c601b808d08ee10aa09fc053034600b4006846308ba11040038ebd00f6021403980e5109e36b4046803308ee04fc14682eb02e2437417286f71d9d0bae01983ff0faa1f643ed872b0eb241f429b80ef07fa13840b5812c85cb3acc7188ed106660c32146c007102a03e40ac83cd032615142a78597091e27a44f2802b108a18cc04b82490d0505c686e86e91d9d04fe6d680331c02215c276809d20aa105209cc3cf071d003609f8dfd001a374c6ef8ddb10ba07ec0168441000e373c2ce81391b9a1444429416fa0fa1f9a09cc05f000e373c2ce802d088204e46eb815f01ca36740b78de522da143c428416f864e427c0ac86eb1b9603bc6f1802f02da13bc74d413980be001c6e7859d005a081404280e51462367440a8dcb103a05b450440c9a0561b92006c13f000e21bc016813f08ce001c3dd84430ed6014c020802d0882001c2508499093e12744228d071a12390c427828d1c6203946d6808d001a04e43b180c904f605bc4318859153905be30e869522e63b2a09cd13b0eda41f40cd85350a6e05ac0b7817110c6144c28684e105ca04bc39d8543025a0bac43880ef02720c4c18786ef0f8a1c7c2d682351a1a2a82006ce0101e238047218053034636b442b808d005e066c752876d00190a3624e88450082101c02f80e50ebe03e484f83cd0326153c2cb881f0c821a24341828d0b96420a3afc49d1b5a02344278e4310ae3804017819b0efa1d7c3ab880d013a14dc239847909c210b42fc85fd1c0e13bc77147e586fe06223ddc13f000e110c09f8dfd0ed6001c418859d093a21147598205146216b4397868920521a5415490331d951dae042802c827f001c031813f1c06374a09fc063000e04fc6ef86931d32378218fc31f02b1082602b8208827f1f94016845700c611040038daf1d4e03943dd8ddd00a6128482e86230c3e38d47748db3062a144c423876b027d1eee03180e508121eec01e909f01f20c840c9905d0a9a15142a785cb0056025c1bf81892262430c17884fa8f77018c2508ddd20ba187c70484bf0f753ad62ce87ba9d4f00b40318441000e057c0b0805309424174311861f1c1238d477483150a264542752c87f103a22ea74dd0850a6d36be016845700c636bc00347bb9fa61eea74cc61f20b91f96016845700c6110400380530942) (ReplayFast.packedGroup 6 0x424a083c037020d146630f85189bfb0ec46fe4ec38af23b0a915c3c7222d433e80190cea4530eac1f243fd809a0ff26eec2291bb92c062318b00887b01bc21e45e7809a179a913c3c723854896261859ea44716442d4505d8b0a12fc82e5221830e06240479062a22307a48884eb38b123aca0bbc48d0626154c04c8503020605da90fc58f079e14c290ec1270d7e13fa809c3b12025486e05a91708a8302dc8dd43119fb21c7438c85410622141290cc3d503250c3e2cb83d50e5a0d5c0a4830f09451d9e046802f0ecd485e15a83f89bc70f2c6f1521587763d62909c59707aa14c2908c46b0aca150a80fc6bf203d483e0a483cd065948361c4837d037a09c2765c3ad06be06f47658fbca41715bc0bd52098af60622251c3d50945481e33e8bf484cb00fc110826486e30dc43a2410989de0b740844325a09a1e0c192520588c61ef2901c0390bda468a900c05f01f2056c0ac515d83f6457440a51ff8c3e1a0a8fec2dd037140fe2f6903e8edb17b401c876ca1d302e4330503f807240fa3b6c10705ba1db22e6c61300b61a2c2e64213842609b2868c01f21d140fe20b903f21a147ee13d81e2a3f3177c20b505ba0b61c42242c48503f947de30f868684db011413651f5809a0992136c5fb04da073240cc5ef1031459e30e868684cb09948b342238bea088c31e51f38406001a8f8c56f074a1c423b3c767021147be36c851ca3bf17e4020846123bd47b62e085cf0cc905d630d8174a3d7021431e51e988ae373285ad0b51f95479e30a8682a3cb012c89851e38c8243928f0c6050c61477e2428428a3bb143c4f951db8b8a19a259bc30b166d476686c8416a3af186c0fc475f8a1e1d7c8b651d5881a102428f40958af202540478559070206228e9c15102aa00aa8e8c58502ca158c39d51cf848a0a7a8e6c407081612328e5c55f090147261e6859502ae06428e3c3cd029206328e2c5950296063a8e1c595029606428e0c3c10cfa3f8a12ec3cd02a6063212bc25d06de095a8dfc11905fd46f61ca825881a30dfc1bd81eb01a10a8636c85930a610a761508385053946ee08d9186a2e30ebc8b85083a1061c428dcc11b09f946de32c90bca36b19648d9c4b9217946c62ba8ff4a35f19f414451ad816e06128d5c3c90e6646728d4c62503ed469e26e810086c70f141b151a586ce1cd41fb512386ce448a8cfc5750e6646228cec3a706b60fda8ccc06703e9465611b919183aa0a128c4c58f0b5145fe16b8ee2a2f319b48584ee98ce63ba28bac3c5055e0fca8b8c119030545be32a8ee589863b928b3c5fb039945862b78657223a1c42871c3a11d361acc3bc886b21c5457e2b587109b5f08dc6d75151813612028a7c7b50e3d451e282879d04a945161ae83f69c7f0d9471f51439d623d6c0e5c5fb039545060d782371dbd0b4e169817ca27f040c0c1513d90be44ee7ec912d877e3f82891c3ab07ed447611b885f10ce1e943d08843050a0954884c2030d3143ae05b904284b308dc12c50e38cba15ac38950cd8cae42f2864c58f0e5e16a285cc56b217112062358480a17b0eec339858b1dc942ae855885ea15b0f743e490ab9fb23f820f8c1f122211ca639485b8a1471ab421d50a187761c6a7f0c58b1fc1204e1b38812a1270e7c359870ea123132c2b985a6814f02c4053508d86820f72187c30f0665029e053802aa1170b0417e50858a9e124a841c74110d141c6801870ea0df0af4817506b87ba419e3a48710a0bb19cc77250598caa1c3282bc65508d64156388904f9c0611f2825c31b20771ed438d503188d611f2817c6b31d9d407e09084fea02715d480950178caa11f2809d067030e010c055810b00553ff615e8ecf873e3b3c3874ff98c4207da7ebc3b11fad3fc626585a69fdb163c2d34fe789b20402068c0d105313f86339871c9faf15d46fe4fd586ce0fca7e9c5fb039d3efe08c82fc9f7b06f417d4eb587520a9c75a4fb189ae147a18cc1d506313e7e05a81829f1711ac256475d8eba124a7b9c12105f93d6633a8ee49e1b0d9c1fd4ee99fae1c72772d0310e39032630e80c887870f0c1a983f29dc316447f74edf8cae3fec76ed12904a90de615e81d506f21ea41424ebf8d920af475f4e9787a23a5a76dc7fb094d3b662c58ed788d63b32768c67d0e393b3e81782e09d9b1c743fd84ac9d970e241384ec989ae13ea763c38504e13b0e09381869d831d0443b4ebfa1fa1c7a75ec2af1d6b0f141fc4eb38d921c6a753c7351d113a9615e85049d370e6c2b2809b1d3304140be4e9781a6445a744c5710b5138fe15b83fa8b5f0adc39a85ae9c6b034c14f4e31a0524642710c7ab0ffd382631191929c071e6c4344e018bfe072a6fec0b5031137ce13782430cc10d261e183491fa9379602481c89bc707a414c4de18bea072a6efc575031137762fa8ddb807e0732390c45d0e4120c642782d91061376601c884f207e43726ebc0651fc1375630981e2852f019c14b4dd38b2a06426e7c2370e721e9c1444dcd80d21f0a083c4f1020d372e3a68744861f019c1874dc38c1218c26d9c609218d36be282879d04b1173687581e28b8f171c2e64dad8a0a217c386485d8c022172113c049044d0c962f683249b3b16540c94d0d801e073a683c06b064645da645c0490bfe0bdc0e745198a324172216c601009a10b2437c7cb07bd)) (q (ReplayFast.packedGroup 6 0x4dae7ec9314a6d30e6438846a78c461a9a9b3c23707361ce2016c3ab00591c4e1cf8712a6cb3f6c8af53639fb64d86386935fa0921ce416a8254a647195c1d18fdb26464d7629e8710a64708dc1d190490e720b3c94652678caa499a3a9d3230ea54d6e0ae8190a6b317ec33053578db2452a9aac6db0e594d4e32582729d4b0ef475246ab8d561374165500b8776402a8a7c3bf229e0c72980c3d10b9617443419300a6a3172c2e886828e3f162438f53318ea610ec0819330a69f0e7c8af5027a642409c849534d8b2a452a923d325248d4d2e0d281a704654d2633a93478d123d82952d32525493f561e38fd4a68b19cc33b8c0aa68716ec3425341876e0eec62e533f86aa0cba99ec3450526391299dd1c714614ce630c85d6a5bf0f3496f53379fa2302a888d1111bc54cd61e786db26671cc429853318d5a3f7a888c38922210a0e11b83b905061ce40e982bb241d4cbe19d8c5ca64b0e949924295871e024e14a8092a65b0ef433a85891d7d43ee1df86c921f63aca187c6db061d019e8e3814900ce483a145c6751eed0a1e1458373050d4ca63259328a6574c74139532984ea08d439c5327a60e154c85d53258ee63f6c3a982db08754c8e16e843aa6430e742b4810502f140be2b78105205d40961d2856f0ee63f6c90590250e214c7e30b86e4a63b013424c531ba63630541a08c42a6370cf419f8c1ea6331aec2eb52c98ade0e94964920aa62f103420384faa62b0eec7f04681872a095233fc67f0d014c4e86192fca6230bf402482faa0bf1094094905ea61f4bf401f82f8a5534aa4540530d8cce3a2a985c3b707b54c2626b9307883a417a0f8c15303e14c162fb8662a60701ac14e53018352069c14d52ffa2521c3297ec2f925e6073212dd12904b51c7e364871ea5f7135c97cc577083a13ea97bc5c50cc54bd60a9814f00554ace73e806b053149562bb8fdea12b1c2492a4e7d853e0a6431091768c8f15dc84a40938126191a3dfc39507c1004676183af0af610ac3df80111cfa48ba4f4c3cd256527964f289e900554bce17c85ff05f94bc61e6832e89230b0424852e1a5c21c42188c3c10f4a0c42394c3bb07c107760ef81dd0e514bbe3989240a5db0f24398919ca5d71cdc72e52e98e9210ea8d7c3c1235d4b9e33b853aa5cb0f1c0c952e38aee1232970c5390e394b7e2ca815703294b761de83c118b94b6e18385049deb081c77a52c98ef24b22033c06706614b662aa854b09f93ef61af8fbc9d9b08fc15282709d8f162c76643f59d8e0fd296bc5c90b9e1a0a96ac3c707ed4b4e3108684a5a300640fa52cf874a1d4a8f9d1f30d054b363779250a59719cc74751f38e1619048f952bd81324af2964c86b0e254b1e0c8806503254b161d681230176060a961c85f25833f6475952bf820215340c8427d860e09f220acd531b0e081c68b40678c4a019c0fc42e785ce0e3a13ec3bd061609f420a52bd8e9e482a95dc2c10db60cba95cc05f02b14ade030917685630ac41ac52b589d63da2959c6e102ae0cc2093c579024d4ac61f087c91fb23b42957c00f03e948d616081c50e4e1c2491a52ada3922a72955c28306ee0c5a954ca75067e28c2953c8490d691f5e2cb83d50fad4a963e590a4a5470e6438752a1872e0e54561529f8b1248b291ac2c10e4e0f2c385923482c7052c0b1529d8d7e048417f529b8c3a1b9294cc0c505053b462c58ed0a52f151c2a98494a52b06ac9325293867e2662948d027241542162a29084a51f0e647e852738e1649ca0e2c3ad038a1af417d431186220a12027c147009d4a3632b823704a9490e1ea9242a51705047f352898ade1c42942c2c31fed035e2b783a5250a05e206ac0d701a94a1e0ea8ef8a50b409c21d5283818a128a3d8c7b10f9d4a0603581f8a4ff165c7f7527d8afa156293dc751214949e60888123005549de80283e0a4b315dc92c527582b206423ebc7d700ce38ca8c2c5bb230949ce121838e85d70e241bf82eaa4e30e241bf82fa81ab0354015526f821a00aa936c19101fe0562935c2fb05fa01240e65269876e0f82933c65717714996161802aa47b15dc20e923d09f539f6088802a9c9b39f400382031c990bae80882eb071d1f6e02287daa4c30ee4930526380ce45da930c3b717c54956162838ea46348c418051f3875a4952783d1f31e0d497e0108158a4bb1954745525b80c207d292cc41d0919495e90991670689070e0e18272a4ab09c4171c2e3071d494e33692518b2e0f543964127824e062a927c2ed04e549367ed924b8732457a340c6810bad48862bc922089bf090c26f5249876e401a923c75107bd491621d81030d5a1402921c0c51c65490636d9212a47f1e848de42a387a20a8a3b2c0450ec93b0e1d78ec2a47b154c246515f8caa457a91dc1210a0148e620e8500a46f18ec38252358bae1b540f9832ea467195c7455231871209da36fc6571eb51b5636a86df0bad0b9616082e4a45f0ebc0c3515d87823d6276fc3a51dbd042601a81088f8b184c8ae466b8bda1f12008c0110cd548b61e08ed0a43b15e490e5217878e485a8fec5eb23f9472e25b91ca9f7f0ebc7df4db3840a36ca7dec3ad1f7903ce01880f28ed700dc3b5431f81fa0c7a26ac40509a93ace1df8eb2a4170e949054851807221420bac21702e9375602d8dd481a30ab406850938ace) (ReplayFast.packedGroup 6 0x47c228dc33f145104767b48f751d76195432b803923b1043617f8103276a16f42e185c10b7e04348df811d253a146c18291c30dca39143da83448b4b3f1c0cb92768a37146c2d28c490cae4e5c55d8ae9058207129cbc5611f8e065c8cfc773104a3f2a643cc870dc21b6c6464c8798961b646274c498ac20e64388834710d22c0c3a78fc68b4b313464382c1068e071432b8bb08a371b0c28d86e10db2312462783470caa311c2d284b32045146e2de85c30b82467c2c7851b0f6a48628cfc5bf233d4c6e2b990c8a56b4ad47bc50d9888a3eba84dd39721413f0e2f985f50e423b4a7d7d1931ed53c4e2b884fa95530eac98d45538aa6152427d47879f5e13ac7c1434795523f0a145c6ed0de20fec37686f10bea17bc1a3828b0f0e4482702c03904023814789878909d63c16844841a9c0b06ec10082d91e252c9e7698f0504023daa145c6ed0de218dc30b86e90bb217d42f785f3051616f486c8657164d14ce7028532964f11cc5168b2707f64f5c15780e921362efc5c68b7f0d661a1c33b8fc4a1374f54262909b27b14f569138bad0a4e2eba074c57709f6154c97180e90929436632b8a2d164e28f4522852b0a5a290c9ea8a4087eb15dc27d430d807213ac16c90d885170d1c31c85ef0bea18dc37886e90dda0c3414586570caa28fc15a83f485172a1414553d9800e3e147dc915b007213ac86cd0d90835456e0038fb905b23dba145c6570caa0fec9eb82b5055e499c5d58b8716f214ac5db86e10db22e541458bba950b204c88280e324550c3637686f10c6e17bc2f98a850dda1bc42fa85ef0c720d1c03883fb055e0c34890cf751dce08047874a85a1360fec0728fb31b8a3e3423b844f1509426e07583fa9d9310f4370916a9d6b13ac89047878c720184157830c868f18e42f985ef0bea18dc2de85bf0de21ba430b86ed0f0e0d1c593c4cb0b490fd61d483f4868f1bb430b86e90de216fc2de86370bea17bc2f986390f0e0f5c1a38657164e3ad4270852d1452489c5b54eb587ae0d1c32b8b27145a2c94594852b0aee3b245954b27965a28b605c82b504e51e1e5168b270caa0f5c1a3cfc31eea3b9c7c682d90072213c3c3909b068d2c9e5ac8b670a5628ac9138b64955313ac7c64a2d945a456c55493d727b22cec5b186b31f86195c59383a91d6a469459883c916d21a1433a8fc4a7b3456c9eb93d9167a19547ba8ee705b23f0a554cb5916b6489c554919f9dc21b92554c3c92356467c1fb8b3915520ea48718b24945b28b45ac86551f1a3dd47738dd91f8528b68ad8a2b145a4f6620886551f194f5e9da919ca2b715c49eb45a58ae6456c2d253d789f615342d453d58aee3b22769ced3088a3b12867c3930cae433a7b9c2c1069a3dca9e9c3990cae419c3df50ad877642b29e8c33b07b943f631984669a1b08dc87e922c83ef07dc0fa85bb1a194f3e3a883e2a5770d3c95d523786d248da8dcc57923714a2e087928a9da30f0476852238ae2488a8fec03523f9485e1d492168a3301b428c40f780b603da1bcc3bd06f1420e1cc90829d7f0efc75f413b80ca04ea82dc56120b54f3653c852d14f94f2e1df8bd8a7932a342958a9ea7431afc21093a109fd4f1e1dd83b9076e2f929e2c4f905f11d861d1870e82f70e840bd414d829a1d829e1cc670a5631e24f9c9f3139e149c4e4529d86c24a724f9c52b0a5a27ca040c1a7010105160868144a78320942cf53bf8a4e318a9dec6270bad4eee2938bec96d72dac5ad852716b92dae296852b16d54ee63e583dca76f0e5c85b5397a72e21da9dac38306f60bea9d9c585077642da6d2c47b1b494eb60d293aca7630eec83f50ed874e43b2161c0130586045497e4127875e049a6d5c4d91b55011e05f804706254ebe93c8186a75b06a4138472987321ca2334c5fb0cd1051626e8144a75717c42fa82faa0770efc18ed03b06394ea653e852714fd4e9e2b1855f0aba2c2a023c04d008d4e961d7929505fa0bec0d29278816702cc0154dab858636aa9d1c5c30ba219a20a2c2c30289476e2dd91daa7430454015539fa4a20f549cec439032149be021926ea46300f4937808a85d311ec5d542e385d20b8a09cc707058204e2023c3ad008e012c918539b8296147a9ccc3af24cb4044932838ea72f1ecc2cf53958e920f8a904c0b724114e4e2a38100a4bf006492f53918af237f298cc6b726313f4e13a80491fa54e3e3338ee6a32b19d48ca5353846e0a128b0c67507424582944c3fd039644d4189425f874a1dcc7ed920b251202649a9402d84be00b29c6d22d2717406c8af5389857a4d9a98dc57903114b561aa81e90016378a920c5e703a217ec2465167a6362d2c59f833b16a9427e2bc84fc9c6702ec08b81828d530f5492082a102b1097e90983ab25aa0f542cb8191064e4b1c72283450e0e1aa41c7809304be060c150909e8f6b03548b3471f87aa498c71946a981fa1aa41654319877e1b2438f87b506313a661ce85691d314e1e1ca90aca70b0eec1cc90aca70717dc36053818d5a1c129b8c57b022e4dc28a1c1af22854dfe7f48eb29daf0efc2c586731dad4df61cc833b21264dee3a490d69ff31afc7b9428b867a07541458ff91e014de611b932ca6ef0efc38f4dad8736093c16c82cf1b594dd61c982e0a6e718243068698a6e302f40c2536f97aa0cec5f1536d8f92)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7428e47b98aa20e1c3dc4809889a34c23e2c44d08a635523dcc0e103251e1611482211a690786114822103c234d2308c45b0605104e2a88387032107860ff8211044208940f087b885ef348402d8d6283c31a2c1c3838b1a3634b4304820919c61e1441a904d08260cbc6a0830b0c221b340f080531a6232dc38382f71a5e115c8f48c4f0cfa34ea17bc001007e09e484090dd1996138469e82f702b64432209c68b1a5a1e1441a904d0412338c729870b0aae15442a581a50f8a34c4204862308721a9c2f1845b0bf617fc6978d331a6e104c69e47c58e0e3754366860d04f60c1428391571a76129424d8cb701c234ca3c2c1a50f091ee61128221042208a40ff81a5106634d468d8d2d0f0b1e146a086091a1634f43858db31a5e45643518d370c3a477c3dbcd3b0d2634ca3c2c6090c6245642ef8d371a5e178c8ef8d3322d21a4c698861f1a75178e3858709034a101c30085d68827178c275847508251cfe261865520b51b3e2ef8447224919c627585e90d6916de287860f0d9d16d633a907e8b630e8c32b905a821b0434404451b8ee63f6c39f843a88bf0f2499944598b220f1c0c8434384021f12145c3ad1fee49cc343405780be00f487740058dda202c002822f043a3bfa002c6ed10161164002822f1e650016376880b08b211040028439045e1e22002c80b000a08a402b40058dda1ba4109880b08b21bc400284451f4a0a2c7dc40578dda084c4058459088a07fc27580571da638f416c834280af110430b9192800b07fc22084b30b6e08a410e87210872141c22f844f1f223b1428d8e3b0f6e0c2402b85b5000a20c222fc44f1e05116622f880b0dda08bc7a586ed101608bc224867086870c241a187b708b21a2c2d844598f721edc879868b08b1117e22f880b0dda08bc6de880b045208bc376878500623ac23c2cb0108e6477c405822f0dda1ba410981ff10a23d8c42787850eb23d6c12980e1013e02346f64851901608a411786ed1d612126046809e902b4314366480b8882079c404c6170c7916de2db8f99089e3dfa403c2d705b238a23c4cf41088a3cca2dbc42f089216da38fc92b252626da38cc91112260cec4864671a40a3d0231cc2011dfd084e10986f10dda079c30b863908c618f231cc22f1e4918de13183fc8837201c28b421388361bb437486f1256a3da47bc81e70c2e3c941098f6f0a6711948a942138426141c3908f6b093a037c6f742138bd214cc7b582130c6e14ba109c5e9101620248268e5308264374306847508ee00e47808f751b82084c75d4533845e117440c8f7508ea14ca31bc59d1cc9183630990e688371bc43768f690c2e110486c41e78836079c08685f30dda183407585b68c1b113c2248f7e8b6f3e142228f9883cf04342f985ef0dda106c0f38f8d088a3e820f3c41b03ce04342f985f50bb21bc437486ed1da63ccc22280391ed63e9442784eb0f121954782451b9ed23e447628e3b1e060c2416c834288b31ad42db88148837185c31b9192861b21240dc41e78a3618e42f985f50c2e1bb40f38ec504023ccc78183d3033a4adc6f88f8f0dc21c842528f7e83cf19c432b86550a36043431c85f30bea18dc2ec86f10dd2185c376844f088a4f6418686e1256e2c9c7028e9d0872018c07384590f86076c6da8de71c6e015c775803306120a04306841b2012079a186c4450bb21c847e1830d1f4919c608686390be617bc2fa86f10c2e1bb47c69121088a01848bb8fa10dc21c8228dc10d0dda1bc42f98f69088a18dc30b8fae837700e40dd428b80c6421a0edcec509d63bb208ecf2109d63c52086c28b0c7217cc2f785f50c6e176437886e90c2e1bb4315810d0a361c7c0ed8b39023a0cfc60741db8e3e1bb430b86e90de218dc2fa85ef0be618e4145862b021a146c1cc85d90d86268c1a081db1ed23de47ba8ebb07760ffc35786550c9a068484688510f921f547ec882f0ce21c624d1cb4306763da47ba8ebb0caa195c81f41db8e3e1bb430b86e90de218dc2fa85ef0be618e4145862b021a146c2ec83411e4a3da47bc8f751d760ffc35786550c9a068442887d5105e272c78081db1346141c64349cba4c645ac8d48def1ed60a442528f769347184c3908f6a8e3f1bb430b86e90de218dc2fa85ef0be618e4145862b021a146c36186db0e3e268c5b083411e4a3dd495a8655191203a464149a38c561b0c37686e90de2176431b85f50bde17cc31c86170516043428d86e10db61c7c1cc83bb13462d744e589cd068242347b48f791eea3aec3e486af0caa19347ec88510e321f54338882e93471bb430b86e90de218dc2fa85ef0be618e4145862b021a146c1dd86c30db61c7c1cc8589214221c443c8fdb0ea2424c8af908d16b62d642bb84fb0a9a3fbc514471f9852297c7708c27097e408a28dc5bf0bb2305c28d86db0b7a176438f8c67205219cc77582d91f891c7e63389a713463da47bc8f751d761abc32a864d10a21f5441786710d063dda28dc9a7169a305c4d18c3d067a3da47bc8f751d764ad435786550c9a318462f88510aee1f5427d882f09ae076c372871f1e010436086851a973f3a5c343451ba4e229e494e8c61068e195432b8c5f173e0eb405c8276821b0b342ec86c3021a047428d8a6d0dc21b6c1608a89151a071417d83bb0b1228f41d7871b0cae28543dac8711fb6) (ReplayFast.packedGroup 6 0x35cc0c587651af117961028d33033a3482149c70b0cd1062e6ab847b0d5a152c2aa84fb09d6246a022c1d10f72329c14988490dd2062c6548045039a34cc38380db197e129420bd0291aed0bb60728d3283171ee4653818b082e0a4c2f28d710d8a21243748d7303a21c2c383891f1bca0bb46a482051a4234cc3478ced1aed247e23d8d790a961554669850309e2246e32b8bb4909318cc69947db8d1e35da374c2930f721f6c3748ca88fb70a4c3dc8d73049a105c2f28d710bbe03bc1c68381013200cc23d89a304ea1f643ac80df109232fa362c70b0e0e34cc3198d730d1e35dc6768d21040a1b123b2c5ff03a2376a362c2ef1a9117963dc8ca70bea33142fa8293082e1ee421780ef03a21c2c38481a51ae61b142eb86170c3635ec17b85e519521f6c374c2631a6517962f289a30d9b1f54729916c8d8b0a4c3dc8d730d8a35dc20b85f5194e074438386cd0eca32a423d867313dd1b361498aaa8d8b1c2c30a8c4e85271c2c38386c523ce1b143748d350e0e0a4c36646e98dd21ee46538de70d2a037c66146e98f72329c6f386951a6d1b3e385838d070e1c1c34186890c420a62366c49d19811b1624d87b9082e329c3628d811a7617d46f38d8908ea179407781d10eca32bc01989a30fb21d640e885f50eca32bc2ab85510a9615546ee824d01be212484746c589361ee46538de70d2a3622319c70b0bf6426220bc7b91aae127465d80df1a5d062e3dc818b194e1c2c20b93591ab5105e3dc818b1aae105c34a8d58882f17d43dc818b1aae1c2c38481a50d22357430a89cb0bad062e3dc8ca701de07443858709034a062c20b85f50d8a11d43198b588d8b105c2fa818b19b2040c3dc8ca701de07440d286c525b21c2436086e9059a35ec2768db28d8b040c38587090a9615542818d791b82195431944178316336408187b9194e07442a58555082e17fc28186c50d2a35e42788dee8d8b35c46c1847509e22d8a20bc18b0bca336401b87b9194e100407781d10e161c2438381a50d9e35c423a891f12362da420b864d0bae1f5434886030d16360441790e50c3a348c6c286c50d991b3e0c58695031617943dc80ef03a22aac3b28ca90d9e268a555c7b91a65062e3dc8ca70e16062c136d3591ae5062e66c81030f7210bc07781d10e161c240d292d9031617fc2768b5b124636d20c5ccd902064b643dc842f01de07440c5862b08ce13b45ad418b99b2040c96c87b9194e10bc07781d1031609b42788b5b08ce379c6f8418b820607441c0854b013211dc0c58b63155613c40828d83167628ac1b08dd48d9f413441a86ce84db07446c5826d196118ce48f86329b8313ac5ad4cd999b21ee46998dc101ca32a26e0ccd90f72329c6f38d7308f637026f7c65516c5268e01989a29bcf1c2c9ac4cd999b21ee46538dc108ea11dc6f78de69be317d40e8870b0e1206946c58df10bae1854702c49b1b1137c627589229bdf07442fa8def04da1d9469b4def8bea1c2c3308cac9bcf379c0e88ded8aa20e1c02b81909bcf1ee42178466998712746614dd59a9e074448f870b0e120e1c1c581a50bea175c30d8617065e349c6cb830b168937060e887b9194e247c0778b59085e1c2c38481a508ce17d43194cd98f72329c0e88cd31b824b6466c8b6309d60bbc66d4dc183a211d423b8cd704da328266cc7b9085e03bc0e883810716069496c8cd90bfe17d49798cdb08ce347a66cc42f0e161c242a8855519b2147466e850f12522d746dad0fd0bad3366669870b0e0e126c8168cd89b67143c81c875e8013143c004875e9a530c1428392009a3f2d6c3598b389a171c2c3838ced85224b4a42bc04910ad18ce31985d6998b1c2c3304ca783a2155c2a5848f04da1232400c0e303251d9e075827483c332ac0fe414389363312077c38701de01742a8805f032903be0f080ef080e1ee440040ef871a155c0778d2901ce038404b40ef83a200fc220808b03c20e341c08387071615540d2802b01de33b469480e701c2342c16692310202057c0a1930f1cfa09d492d91df1b66347c6538cbd1aaa33440d1805307fe1d9a6d9c4451a5d34a622081d1007e022c0f0854b0aaa200498e901f10b933b60f084410aae152c13280eb01ca124c0fe88019002113c2228d62900335542248d5683c311042ab854b10023354676826501d6039424981fd03c133b622081d1007e018c0458409071a155c0d28ced01ce038404b802b1a16051440d4d0b83a20e341c081c9039e17ec13a4ced900234bc220880119aa178c30f87b699ab32dc6ac81fd1a6a03ac655c1d10aae152c8fa863709252006229844100c620040e88cb70882018c01f8409034a321c0e78d231956113c6b84cab83460b341ff838d0aae03840738cc11956025c029802b246203bc66a876789da1d9a65bc1a50bea297a643c70b0e1210249de4c4f8e0e1a0a624cc790cfa2fb2244c70b0e0e122261ec6931a752d3638487070c4a0cac3724b27a06e370a52fc70b0e12102499c429385261a22514c67317f1272e38392d6934711ec20b48518e16202638391fe8f0b1b246a88d29061233b2110c44d1a8d078622984551aad074620981d103c21e14110822588a634ba0e8c38d044220240f08441007e1804292822508721e14114838108aa34cc8ef81e504ea42a40e848098442078440487849017)) (q (ReplayFast.packedGroup 6 0x47ec342476787a2470a3afc30b10611c9622085c90b8218f2374c2b31d9512162c984848cd31cc490b46378d8644e2311c4ed1bf1183e204840d0a3a47740b845b78dce14722d0c40b081a16842d18558885b183c20384091cce10b42db844d1cd5183e2168445085a10242db84531ce916de22085c90b8210242db860f1cf618f437981ff000a1be473b8e791cc21a7c1148e4305b20bda307c4450b6f11042e485c10812101c7398e670c7a1bcc0ff80050df239bc7388e5f0d3e183c10e8e4b00b60c2c8d087930ede16da2f1d0a5138114962b7904f23e111ee26690f6885b11ec21680850a4a178c458447b8c6e11ea29fc2b3037a09ca23dc47b085a021445e4485881210348f7447b8c4615bc7e4847b090a10b420388250ee63f6c90591f10132192c264831288f7149429f88250ee63f6c905847b23e114fe311856f1f911216311856f090a167c2bf853e890b149420388250cd212144ee453f881210342cf85810b0a278c8f789ee8a4b1c943118525085a15bc203853f090a20947e4875e8a7f1d9c37486230a4a14fc4fb4767885a132439247658aee4c5a374c6230ade1ba42c1859f104a1dcc7ed92cf09de10ea29fc53f13b91ba639286230a4a1d7c216453f874a15bc39f915f0caa14fc82745258dd2149420385a10b4633d4800475f874a15bc014801f002e0094264905713c91c9631186e9880e39a2311c62308591a9e1dd83de8c4712fc2598085117a1a9c2b986228d4f173c2e08661074a1a9c3bc886b0d8b457c45546a7a416026445586a7080e1b14367c4791cd91b162038da28c87190c04288b68c87149c04288b08c6712dc45544858ee63f6c92292ce885b190c4e8856f0c66272421688250b06167c2598485096e2712353c47708ea1792334c7731fb64b3c278843a8c67190c4e884bf0c65190e3218573138a18dc4e485cf0b82101c33086550bc639b2321c5cf0b9243244eb86830ce633e42c890008c6f101c20685710c6e13f431fc6ad0206035a31bc407081a3c4a319c4e10ac210b44f98825114a167c2bf814b23a9188e2058407239a123c32585ff8132179694891f08bc713ac27680d68a4b101c73944858816101c206857709f64b8c24786ad0c960264964442d9fb61dcc203843b259e1ab408184ef0a02272220bc6410c860a7a186c61b232d0bde2f58039061a19c2177c0610da10a4e1d186570ac21c420f2c1e51c56144c73c41e58a22143c71641d1893a37420d1c7250d05048632093430cc103be01c91a2808b011409081e501de13840d140ef83ca048402285e301de07446b88cb70c2e186c14941d183ca048402285e301de07446bb861f0c421874149cd6305ee1d7c6bd41d182420794699812103ca074402291f50d1e35ca148c6250e010796022846103a201141c0860107fa0e3424281e50ecd068e2168cab1a65062e3478d8e824304840e880450316178c30e86230526068c8fa8c3c834738146b3418b8316068c090862b05220112176c3a5200e47c2102cd1b040a34b20c5c1a3008a18040e8854b0aaa0bbc0c541a3824212cc0228601080e1c2c384842d1956068c8728c3c84c7169c39b41e19a62143c6a041a3896601142168cab024230f402286010bc61874259842d1956048431581d10346098c6658c8b10ae1c020d1c0450c0214942f1861d096610b4655812103a24c7416680ef03c2068a131c0450c021494259842d1956048407784ef1a7a07861778d311a5a346c1318d40834734f42ee8d311a3635040a1c05b0d3e45b487a86b482430114090846303a20a4c6bf91f51a69048617684b3008a074498e804d10ba07840d18d31082e0484045805d0d9e050a20bc38107161afc17e41a3808a21740fe81d10c02155417781a285db0114207845719a90a4e0e8804507fa192c1c68381052609d417680d90d9d0bb60e8804507fa192c1c68381052609d417680d902850bb60e8804507fa192c1c68381052609d417684171ad10bb60e8804507fa115c17644178526192c0e8804507fa0e341c08275008a105c22b84a101b232f220bc1d1008a0ff4176c0b903f9050e24e8142852701142598cab085a074431b81e1263a101c1c685570a9615540d280df00e6025c9d0429183a242a498e4263840a45a20d1c8571da9062e42b84fe80df1a3c6b44045808a068c65b8d310346011465b806f0966329c38587070c66359c348818a834701bc02281a31aca0a4c34a8d668347068c131829105261c2c4048d88852701bc2598ca71bcd0a46349806e84c7068c03784b3194e35fc3198d348347102403784b3194e1c2c384854b0aaa06940d182631ab2360423a861f0bae17fc6c184fb09d612cc2a8854b19ee169c2ce8c9284db37340c942638d2a01ba0d1c69100df1ee4037418ba3ce35a2083cdb121b901be3858ca704da01146b18cb71ae21f6c0378d49008a358c65b8d710316355c2ef80ef0e161c1c30f85e50d0a34cc13182911952348459389a280df01146b18cb71ae207440838d2100de1a3c6bb880f1a65041e0228d63052635e46ab8107196e35c4383868f082d041e65b8d710c12068c2ef83ff081203bc0e8870b0aae1c242a8854b034a1a9c42b85d71af6334c30f869f020e18fc6bb4293808a358c65b8d7108121c2c38481a50bfe175c30f87da8317329c1768ca90526) (ReplayFast.packedGroup 6 0x11468284eb1a2526261c689889397406c85c49c99dde080c78d400d81be00324ddc3f7117926ce06992de934312dc25d89c4933b0efc83f46cb81a61b2a47ac0d31cf905ee3b9817a88eb11dc23a8da68817102c20388f4932f173c2e08662932b39a46d28e7e9313011413849839f0a3e642238faa92db173c2e4890f0d051e26153878891eb15ec47a496987560fca487c3f7090a22f2362c3990d89121624283d50b2e243c2e785c90052007c307868724a21b6c93a490f82721c9438385cf0b92165c72280d3010a256c34384bf0cee0d1439885a3032e0e6447290b1121e27124a2c5810e7d233e1e48944885b10b446749458e62448a496c1af001924a621884a69247065c440491f87aa0a82487c57b2001240e1e785970322484c19383fa91fb0f340a4884491b31afc91d440d82362362125c409081a092a477c029002e0ec4477429585960a5247ac0b7091d23be05a93910262060a46fd24f0885120625c8480901f39144079250824f02dc09348d9880e103484f48bd921e22f2469c3d52385231e2bd91ac916f0edc321c39920e1188e1cf90032125178e1cf908d0e92424a125c595273505e6802817882c7220445e8197242e227a0a6c3c7228904e609c83f702c626ec2b0814d080e103421688df237226cc84988690f663f2c4dd4163810a058a0dec42d1205058e1fb872513a2058c914922713e5058e39288b6829b1c9404288b70e4a04e404289a912ea48a408c842b13921c944e285cf0b82101c33086550c4639b209cc13907ee101c2068163130610b40a681bd11a5058e12585e301120e642168163118e0d0498583df11b20eec4a245e387ee1c94203840d13a210b40a688e5237227ca24fcfdb2125092e1cc813902c6092c0a68407081a06f68dc81bc861f0d041f1424b87ee1c944e88983011224b41a0930b07be26741dd830f140d058e09c83f7080e10343e58fdb02c6092c4c191b9212627da125c1630f963f6c0a6840d0ac24a8c35691370379058e3e787b3029a10b41fb88fd11ea15842c0891e8273053421683f7080e058c47e88f50ac204e43e58fdb25461ab4293923b11dd04e60b1842d0e4a239404488c7073204e419f930a82c70d84206921d075e04644e581630d5a3efc1c1818722e2151406c8192837b190c4f94163829a0e642b092a310d61d4409c930b067e27cc04489290a4e248a09cc36102c61ca4160842d0e4a173c2e485c1003e005c01285e311ca275c1d781190e0e18dc09c82f9093e06f40f4824a8bc702241eb842d0bc6251618789028bc70b042e485c1003e005c1d7811925fa0be4022849f0e4e18dc2f189688c6f0f3c95d4163829a10b41fb8407081a267446c89972372149c4ca414d873210b42048485029a058c4d083bb07c210240a6840d080e23648dc89950f9625147ed909312d9058e2428399085a1c94203840d139618dc4eb8903011246e449989fd067e4c2c3e58fdb212626241b0816293970fdc487c725010a274231bc7250c6e272c19d833f12ea022448749cb8b0a15841cc930b0f9e1ecc48fc4bf0b3d18de2c28561090a0e641eb842d07ee0d8431b92a30d5a247c98587c91fb2428436189c18e6e1bfa48fc42d06c21c9419f891f0112058c472491f86c2058c463463788120534242872510be21ac3a8891f128a0cfc31b89d7011224ca31bcfd9081a161431b90a0928b10240a6836111b2058e08c8162923f4c2c1ef83bb1341246e2c290a0901f034c343460f81a639122e9c0e11c89168e39289a9010a227a114c229039d0fde40783f68b430a9c81e43f78b9e170430786610ba61724341872507ee168c48f86731f82195426689c487ef16442e785c10c1e19842e985c90d060fdc392840b081a16a42ac85a11236247e26689d6923701141c685c90b8219cc6c488150a6609c2307c5d30b9e172434183f70e4a17042058407081a15cc263863d13ae07fc33985910b52156437986f9008a35746c88d4d1bb234422e9d0f70ba616b41fb85cf0b8215142b885730cc2021437686f31156195425c8409080e3e543c3860e8ba716b439a85d2916f10b447243f787ee102420385d31163133423345d38e4a26a41cc8e9712b6203c4eb86750ba643dc2b989c5109312e4418c6552179203e2e785c90e5e2e7c1a245d38966132c85889c487ef203c2e085d30e6a16441e385a907ee15c41d386c10e09205632a8657128916861c085a0901f441426683670e4a2292404c3c71b391f6e79c8ea304a636e23c9c2290c791e261e290e08e4b203c22487db0e4a1e4c203844110123ca23afc30b05b22052392c80f089a1f6c3c484410b92170420380eb01ce1c9479586f30dda3cbc6db8f310c7a07fc114821d1d423bc4018875e8e4b03ac407844d0fb6101c39280eb080e3c52392c7251e55203e3ed880f0812101c0758f26901f101c3ed840908821e4c4048f268fb71f6c2278453088a1104204880901d63e4a404c5c90b82454a3edc789088a114c22784410b92170420487db1e6a039c79b8db9006618f437981ff045208743768f3d1d463bcc3af8f3e8fb7114c22284091e2e3cdc392c2310e491e263c48725080e1f6a3c4c409080e1e2411787db8fb611142268f868fb710242038f7f08a63e6a3dcc5750b511e4e20484070f263df422a8f7a8f2711342248f808edf))) (q (q (ReplayFast.packedGroup 6 0x14742878673191909e610480451a2e0ba4101827885d306ec6ca813d1ade08242268607008a345c2f086eb0c62366441a88330f06394c8fe81fb094a337c6778cc702ba03e403280f704f309a469541bb827a35bc10481bb1a5609a400487090e1604f46b781bb1a56439431081a7089a18ac10483390aa215546cd851d0a1e1bec35e86ad263217f46128c851ac213a42768ecf19be0af41868c4b06aa2d720ddc44d008a345c2f0820300b606ec6cd91e122aa45b20ddc05b008a345c101844d0c0e17846e181d910660c147298414831723d492d413d808a345c09e818b1b0e080c2e7418b827a0c3466f85f11b3608240228d170702152c1c585550c321bdc6cc830105ba062c6b0850309e225e452f85ef1b1e1a7c2f58671109a1d1c32b81ba8317002466f80451a2e366416e838b07020c0438587090a9615542f985d709fe13bc4bc413d8be2366c2a883870716155409e8d61031633bc2908513087a34ac19b83151896114c3908d86831704f42f88d9b0316214c6c3418b808a345c6b085ed00720824384860508a6041c13c90c71b32337c41a82f101f20574826832501de010c270938305d104f62f8818b0c4e18643198d9b1b0e34ac6778513062a04f42e086fa831717c46cd80451a2e15442aa85fb1b0e17840c591e110661a2c3198cef0a42452421e8d2a8c67082402087df0456350a0c5c5fb1b0e11546be8063031517ee38587090be6434483b45f18aa20e1c9ce45cfa29a34aa2e0c4f919bd08261048d4288f300240d3870b0e1211342228d871ac2186c2f985d6882b187438487070dca141c219844d000a361a0c5c7c323be062c6ca420981d6354c02285c108f210546c387031afa0824695819d0d263652104c0451a2e17843048631106a20cc3c1868b0d8e082466f8cef01f2017c21c815b01ee35ba23cc0090b82354c0228d170e161c241c0854b0716155411784791a56080448a85cf1b36185c2eb85f1275617cc6cc84fb1a3d173e1c3838b0d860cbc869447981ca05d423c45c19afa17042278d608b8335f42e0822f0aae152c58084491ade206407284928b8311546c3430d83fe011468b85c11aa610541008d2b1a8605d4072830d01d611e46b0844f1af917060ff8d430da2018c075805d1ade35f424e8cc685d335846c780451a2e0e342ab83810a9632cc13b849504a60ba223ccd8f1afa011468b838d0aae0e042a58493196609dc23c8253175512661c4837f05f1013602683fd0fde126212bc1af04ad02ce00480a90165168e00480af10791036004803d07ef00ac052812a84974ea45404139801217ec8f1401f87264232004c0090272007a004c3f7117a168c00f824b001210344f940098b4600241fb88bd032e1c9447245a3810a007a004c01f010a002228ac23f080d002600487251351126e06991c6881b103400f44859fb23b42216c0d307a2102e11f82a9053d102628a8d9a880f0f4471a401f8e4a007a0b1c5950d95007e4dd8485003e230c2428599001225b439b92ca803f00241fb88bd090a007c452840702c61514365866510e23f6c36285a282c7007c6fe8009003e101c0b1889e880f13242054163911212144618633219900a61cb86a6804b126c741401f8012248c44f4009885a007c392802500120ad41d483f700520f1c1f981630812101c45286f901c2119a014c009056a173c2e080b521d623bc8c086610a7e110c42b8272803f002415a83a90052007c404918f07860562216c009037b0ea415a8fd4804b0fdc45e84bf004a06f41fb88bd0b060f1c00482b507520fcc2b0859f06ca208c3b28fd91da210b2012c3c700120ad41d483f30b9e170487580250f0d06f648781bc8f0f19841e38009056a0ea41f985c1016a23bc8c082730a7e215a2e4c585245916d61e085b48557393c74682811ba100961e380b51bfa46042a2935a802f02d41374009802e0094440802507ee002444488bd0ac612cc7fd865710ce1e5c39288a50992454445541cd855625a200bd0eb102a0fdc00484cf039a22441d58025001200a400b80dd230204c41ae90fe839b0eac1e183f7117a12144488025001212cc4b685c90b8200a400f801708ca039c0439181039a45dc098829d06ba1ff43c34891801215e407390408ffb1ff44e482011de90d8e1e08d0c804b009415b896d11220f141b1837f1c692246012800909660fdc45e848501121c944eb89410b06256c32b915c902b03ac0044787920e24cc48586570b0a4572012c00901d600920a6c3a702990096042802481033f6c14940258b9e17043318017039a1c944a089190cae3aa40d783c7202a25d2004c081010a0fdc45e84850012009407283f7117a25b44618673097e3d1a3b2c3c712da1724069829f231e0a741bf8d0707e519964618ed111210206392800907ee22f44b68409121e275c3398135097e3e5c4529227139e27cc28787650dce3ed2012c407132e0c4a004c3f7117a00244d080090b921704012863d0f0e47b4012822f1e8900962e785c10cca1e1c0048fa71e8a10247ca84071f06111c2e08029003e005c01282af056e02040e68f0712311e1e0048725128219644e24009880e102423385cf0b8219944ee84410812101c6ee8007102a278c7ca8f830de61bb42f68787001205c24f1c5cf0b82199440a8fb293bb0fdc25f88bc93a3) (ReplayFast.packedGroup 6 0x24022838b070203dc17d82690bc2062c02c8209034e15441c3806f06460ba43039125009620d441987831ca606dc0fd80ef194a3394035910a81df00240d382d9196233ac03580f902b60fda037c04507160e0407b82fb04d217840c582090cae06d45c28783131220d4685912500dd0166104818b04d203dc02c821b044217840778d451aaa081c3039125106a20cc3c18e530d8e07ec6678ce700ae085469740ef81de34b40ce8d4d0d2603ac6a440ef840e37642f080ef1ad608b441a91e10dce35b2116c7bb04623342077c2070f7637642f0866b224a0b3441a904d01de1384118822d01ca332a118c551070e08940c8422d8e12336c65086c1134617dc66b422581f2056c01e8324844301142a8838704da340210dd14d031508260c58269041209a40c5844d08aa45346b191df1ace01bc6858d30841345343e2420586764c2a0c5c2690c5603dc02c804507020e2c0c58205046609c4112820905ee1b9c17d82ef167108261c3838b04e20cb4022862b046608142a8855504361b9c1048e090a3d0826022838b07020bec0208209070e0cb43158233040a1c2c3848707066a1b942dd84290cc608b4243829b05de2c7a10dc62b0e0215542a885210082082431580450e160e041c584f9260a0be410d881b044209e414d8487046109e63838b21165e2cac58f86c903c5089607b805904d2062c13880450c5608cc10282790dce089417bc70716c20e1c1c5832d168615442aa85210f0a2d7213cc0f7070e0e2c02c8269031609c419680450c5608cc10283810a96155417d84fb04f22d0c68f8d4f1a4e0c24675427981ee09a431587c500c609e2138c0450c5608cc10283810a960e2c2aa805705f20c3427e827105d22ce459e87c508720bda138c045071a0e04384838b00ae0be42aa854b061a13f436085f704e216ec02f8551070e1c1c1f987370b4e039c83b829b0f8a2c92186c057070215441c3854b0e0e010410d83f31fe21cda13cd06d0e0109a607b805904f209a411786f3061a37b417443239ad60b646a3430d84f209a402c822f0de6152c2aa830d0be601048c58ded09fd0c361c5827900b209a411786ed070e03dc379830d065e01141c082fb0e1615442a587070aaa13ec17b8c23167a30dc60983bf0646192c2f788190cc614741f38c3318361b2419f8d5087cf1cd461a84c50b0a3d641538bd0864715542a584fb008a0e2c1c082fb0aae0f9c19142f787160e1c197804507020bec4e8840909d6353c69382f71b2d10261c58387065e351468e82f71abd0f9e32a8c2b01d61232191c5550a9613ec022838b07020bec6a58d5b1b16343c69284eb04022cf2186c04507160e0417d822f071a155c2a883870a96155430d80e5256e05d431e8277066217cc02b84fb092a0ba483d83011ab632b418684eb1b150c365c48adf013630aa180c6570caa2e1a17bc201166d09a613c80f700b201141c0838b04d21bcc17d426980b203dc13c84130de60e042a5855504d217cc0208b01231613fc0ad9209226109a61c3838107e61bb437983010e0e1cdc2cc80451a5a340469e8d411a5e1a7c01c82f71d6a080422282691a350c0637982ef808a34b468082d91a790ba602282e91a06344c16d8cc885d3437c16c82dd19990a6e0228d011946094c69b41e3808a345416b8cdc831715441c3826c81ef03dc0c581e305d234d20f0c46b0a49062e07b8059071a0e1c18081e11a360864030829b0646062a14dc21900c2038442d4269a29a34c20f0c2ef04061824134830d0c6220cc14d8e530e16214469885cd0c1a18740f0429b861a074c1c683870e0e34ec14d813c861b11342298d311a5e21448ef8d3b0d1e34da180c2e901ed0bbe0228d0105d315441c3880084d31bd41344267847619449ae850481ef0ba402c81e304ce03dc2a883870326037c3db42e983c609e62a883871a6a09b606f819284c74d9c3e540f784c634d4699845504c634d40228d010bc2346c10186090aa20e1c37a86ef0c6234f46a0883510661e0c34591fd2292332c67180f902ba017c07b826d1a6109a602285e10bba344a133c48903c6099c3db8d3484cf0164131c5510a961c1c1f88262846334d4116cd33089634c210dc54b0aaa2152104c045071a0e04137848b1311078e37c8058837719dc3398c08827b19dc5144059808a345c104813d1ade06ec6c38059061a337c10d8d610bda11143b587d51ca608b469581e30c1908b6104813d1ade06ec6c38059061a337c10d8d61088a13b42aa854b09fa0f9c174826919de1024642421b8376361c2f98059061a08242a58555008220448c540598376361c09e8d6f041215442aa80590de2078c28e821b088a358411880410fbd086e6778d9b070e0e2c23c8d2b066e08c418a8b4880b306ec6c3813d1ade082402c81e38de2143c6cd40598376361c09e8d6f041209e410d8d950c1601643f5826705d234ac02d81e31a8608b4383867d16c10ba62a8855507ce147a02cc60d086634ac02c83e719dd086e00481bb1b0e04f46b78209008a345c38587090c2a086c48a86f70bae36642ec85f31ac21db466f82e90fc618341778d2a85d300e4826878301de1acc0dc421b8c2a1c2c383821b1a56184c02d860d0fd6099c3b742798376361c1048b5d045a350a0ddc13d1ade15443838555089a06ec6ca82791b36)) (q (ReplayFast.packedGroup 6 0x194632b894e8c6706a40d583a9071d16be19d82bd21f504ce0998131002a00742d7860b011518662c88ea68c1713348824605a75a43a413745fd834e007401381ab25e205622fdc573099643da2eecfcd21ad04c609985d10b960054013889311360e4c2ee872f117e04c4095887d0b223a5c44686850cea17ec89784b3099642c445345fb9126170c2ea86c1115a04143598e2282630eec09988930ba2170c00a80270baa06942ba8fd7110a198c32b85fb0d8204c445686b30c4645fc70f45fba19a12cc25e84b90b4e2284453854f24b1177609985dd1fae22143dc858f117e16b425990cc8bbb04cc44985c3002a009c2ea812b10fa164474486c1115a04142ee45f187320eec9b6908c8bb315cc3ae43478ba2170c06083b10cc24eb20edc657119104ce0ed813301062a1448941db82660d1c1b3897103fe17442e585c3034a021431e89a50c5e076c397858f082a16b4744832311b603ac07389af1356198487182731279076e2e885c3137a076c26593511356198433986551f75076e0ed89a4868f07fc2e585c3034e0694042863d0ffa03ac2d691050e5e269431781db937a4d4433984bd1f5104ce74b8ee102661cbc9e385910732174401181db0ae244bc25984cb099a11c402a855909ae17641a383dd0f921f2c7ec8fdb22be26444f58eb313bd17664c2883112ed0d1e1eb833b0bb220c44c841db9d2e3b849e3839907ae076c1ee8347211a10a60418718868f3b844b5833f010624320edc7c90f963f647ed81db212617c20edc993225a27e2099ce971dc216442e885cb0b86005401385d5034a16b427f87b9244612cc26686870cc210a43608133068a4f1c2fd834703b619544bb88070c4517ee4ec89f912ba162c32a92148bf30af419d902e8be34c544c245ef8ae243222f6c72f123d17763598e288bb326f419d899e8baf21dc7f045cf8e7221ba2e6c51d0a3e1b0c09b904a8b831f2486b45b38b264d5a286c8930676226a17cc015004e06ac0d282fb05f21afc09640018bc2370c0ec8835000214322d5ce550a63094c720452f89723e2a289c29f04520a6219ac18b066a1854233423384661ff448241fd91b207f494e44f584224ada00cc019001e13d2288c5670e7513fe2c88322895f10c425744fb87a2034c0c644f58b22013c067818e89e3078c85c44e983c6424a244c3ab0aea377c2448186891b064c963822c839b0d940e6448b89ba0544290401b8042006c186448988b2010c9154487a6be1c4a23cc39920ce0f8209cc23f0271102e11f840b055204e614c900f027209ba0bcc58f0e660f242984029872e05e4014444b8ee63f6c998443d89fe479427d4439890a1f22219c7731fb64b3c7ff870e882b15d48c4426184c209ac1c74413897242c203fc925129206bc4bd407580fe01d401540338066468a021c08f00860022204c19307ef0dec0c443e7874e45d21c5c6db243d0cd6320861f03150cb635284f50d810c9618985e7000d03fe38383d501fd0c8e2b984cb0b5500260048dd6863b00249d7430d80124e92184c00925290bde004926485df00249cc42eb801249ba174c00924610a6e00492788523002498c427980124bd2027c009009d09c6004867e8023002400840d580120352134c00905d508c60049234845b002491042298012478a110c0092025086e00486d4841300248e941ef801241820dcc00920c5029e00480a68277002409d41b7801243c20c5c0090bad00ae004802a82e741dc2e2847081ef0ee43d487cd07b903be03185b280df0d3c8534059807e08a202ac00900aa07fc02c818b034e09a431580f70e161c2407787010c4a3b242eb81730bf206dc0378d4d0d1e352a0dbc707205103be00481a70e161c242fe8c8721ca03bc0b9c0451a8e081c68440ef80de353469680df094a32e2037c045040e344468080df094a32d202ac18b229a002402c82090316069c134862b01ee011438585570e1215442a5855500de05cc30380ef036e06e431285d70d4617641749125009620cc72981fb0866338402a910701f2035465a41b9801215542ab80450aa2152c0b980ef034e1c2c38487070a3a2d7464687010bfa43942eb8d1103da481a0dbc18b00de15542ab80450aa2152c0b980ef01ee09a402c82090c560e041c581b70d86147461293c50e0106de004818b00de15542ab80450aa2152c0b980ef04d2181c20080f700b208240d381d30e161c241c087070716345431285d70d4617642fc82fb224a343c4b98b3918523094419858b0a3e1b8409b9107181e3b341df8b85063a194415f882e81df0114283850f0a2234545a68ce080df002407b82690316016410481a7008a1c2c38483810aa21c1c1c585550bc201bc2fe84f90bae0be430186250c62147441a878301de2ce46148c25037207bc01a8c0f0d923372077c00904d2178407b818b04121c2438581a700b201bc2fe85d70c0618c441b907d1066394c41a8783008a0e2c1c084f905f21b0427085550aa2189428e86ad0e0e03bc0db916d0a1e00045ae8c8d0a5e13dc0f685610ec22fd40f1c48510bd06de6a382d719a103be0f18d5080df002413480f7031601640d3862b0e161c2403785f90522175a037c0f704d217840c582090c5601bc6a58d671b16181c89282d9106a20cc3c18e530e0206e40fd800119d210cc2838b4c80df) (q (ReplayFast.packedGroup 6 0x4d7a3f5c2531b5909f6140827c8fab4b1c93641778aee05da3e2c58b1dd11ee61cd93788ea70e743a947b78b123afa18ec3af06391eb61de91948f0f0e8c9464231869e08c23b7c597273d0b8e02282e2871b0d847fc4269871a09a2150c3c90e620a823b6d163027639123a3c3ad02651c9648988c5032e24aa36ac3a90c09005e1d880168d4719dc747468d8b0a1cfa302c5d10b8606a40d286048cff0d7c099464381060b8231dc1a70cfe3bfc1018f528c673924170c2e11135184631982328bfb0cec15e93748bbb158c1cb93b28b4b0e5c2d245d9917e46cc45345218cea130c9d8431782621cda0dac1b511b505a62e885c301821982098c3d70262148418b82f9075a05a444285ed0bf622fc8da88a68a430c5c0b483d70ba2172c2e181a702620d3c1af8897110617b40b185fb117e22343428661114e075433a86551e150da69ca8ffa862f0f5c098836102d216342e581a52386052c8e293b5062e1b9c29185210a8e184487b431781c216b217fc2370cee446c7fd416982d2172c39783450ba22e7a0b4c2ff117e05a417f8ee1133e0cfc041892e85ff06d40b4833907ae04c41cb824f10e24c52127c56f035606943b98fdb0e1e47c4356864b05fe0bec08183ad02fa0264127865722be250a127c4cb0bb105a61278ee1036a0f5c098824f06c20c5c1dd81690ade06ac0d283ad05f60cce356864282d30eec1cb83dd0f921f2c7ec8fdb23e205a47598ffb12910c5e2b783d702620d841cb81ab034a3b8474b93c712ca435c32187cb0d5a3f6c17d8ffb075a254a127c3d7026206d42e585d5049e1b941a783d702620be41d685d10b9600540118885117e17ec74b868d114e030c446867d013636fa127c3d7026206d41cb801d004e093c0ac8317117e225c45983d11d66177444643178b220642127c1a7069e17f419941b590fa06d40ed88d5049e084c002833f11c218ec462424f862e093c4758567076e170c00a8085010623848c588c50c5e0cfc7b384eb0c850c5e12788eb06c21a8c468424f8d860edc1cc83d7034a4a7409888d111f20cec15e83dd0f923f643bf891b063623fc09b9164836b076c46a83b707320f5c0d281b5253a04c446888f90676093c35683dd0f9a210c18b83690dfe1c04315863b0e6e238426292530d390c5e0ed88d5036a069494e8399076e234419d83dd0f921dfc7ec88c5057a1b5409b814b062e23c40ea8eb31196183c47f46d5a69a23c4759916511fd093e1eb813111f21584468833b116d06d60ed88d5076e0e642e588eb0ace093c47f81b50d5a1c3c42f8fd91d6623c4321833f118a02240a591c50606148a0dac8eb03b623540da86a311a20d8437f46a3876e14c619d8622836b23ac0ed88d5076e06d419c83610c4623420dac24f07ae06d420cc1310e6d06d60ed81ab034a0bec9da83ad083223e48e181b48833093c1eb8418849f17442e5880e83b7069c0d58357241d06d646a83b711e223ac2b388c90732069c00a81a5004606d41ee81db10be3f6475988ff0e5e43242b980c32746239c32e8dc51e1e3b9c6c6824f25b5076e0ed9368836b1f243e58fd91fb63acc85c88ff2636239a0b4c6571275059e0418169046606d409882e11cba06d40b383558de61bd49a542e190fa065c45c42679c82396472d8df70bd61a7c27782dd254e47f20eec1a51c1e3c8474f82dd112506d60b4835f269617442e182f90cc60dec16681ff034e005401381a50eda1bcc37682ff214e04b427081dd1e423c7474f8f230bd61a7c35a884d0e8e195c0da41dd8ba2170c33181a70d4605c477b830b112d06ce2d5819f1b4d05a600a801d004605a41af83af26960c3490486f30edd067e2988da082d30b840b3c23302621c9444981670ba2170c0d286630daa22120b3c33906aa069c0cf81a5112e221443d88b9076e0af42b0875d111a08dc86b86430f921f2c35886af0a0a3f6c0b381691a3233fc13381b303b91e160d381ab079e4cfa170c2e126961bcc3b6c5d10b86198c3b642e1846604c419c83550dea1bac39282e1016e1dbe9d1876d8dbe2212170c5c30baa1b04356918702061db44bf8999057a0b843ae92130f5a25842428a028edb224c44b85611ff91dae2b092a28ecb4ba41ef475d834e06a41e886708e4b0e4c1ca89388e33161438e4713846e19d418847098e0e0f5480846e19bfe367c1298e168dab195c7ab8ea905b23c72286c50d112d1b1e1d1873e8c73069c0d28eb10c723c92119c3c704651b16149823721b519ae89e829287f321c4768423384660e041fc866b06ce0d9411986f90cca220a335c23307020fca332c1a7034a34d468082031a350fb632b865512850b6e1ae83f2846706a40d58233074e0e3a119c233035206ac1c783ed06ca3c34335423385b608cc2e585c30cca2212352c71d0d22167a119c1a7034a08ca16dc65705b51a8e32b88848ce3034c14c466b91261a8c44242dba0220e9c1d582db07da19ac33886a51e1a2212352cf0d0d47220c0d7867f834a3ac2338c3ed074e3c34449466ba0220e9c1d5836505b70b6c2e885c30cc63c7216dc3fb034e069416d934b0ffa23148f8885f1fb204cc398892b125e1614916930112110b6e1fd85d10b96170c33186f305b6199604191ea85b70054013812b0cca069444982d705b63b8a332c1a51126387470f82d91c0d) (ReplayFast.packedGroup 6 0x3a2a01cc039036b037c7224169897e15847ee403982d206d40ed83bb044600e444282250456195c82e4225807222140998657075e48242ec422382d219cc0da81db02620b849a88e8f062e076e44d81b5a6a205a40da822310e208940ed89b6844b04cc1b091b111b60e9412742239da2085c4ab41db836a05a43399351034e166410b81db12ae262c041891303aa1cdc78841b5844605a40da8397044a089e0cb8fd0844b088c0da8397044e05a41dd9351262a19cc43c82250ea20acc0ed871f07b908ae01c816926a219cc112c5d10b86198c39b86511f81088e01c9351042e020c15c4169a6a226f411188bf010624bc11282271406065c47f8217057200e60b48038844f04cc8d88130844b069c0d280eb010a393425e89d2844708bc2e185cb0c7a021445f4217834e06a406982a2842b0cfc1ee41fb846e46ba0f2c4751b4500e60d481a5016a00e20e8c99508ea1b3a0d0c93d11b6026c4d5419d92ae24f44d58237074605d632e912b2171056e85c891c820f0e8c85c865d1db903ce19f889681df0ec4808408d8a964042031c2f90265018639a814d026501661dd847880a31e04420869a807f200469282011a9500e61d88276806f158423c403387fa012428040258af206e47ef400b80163a140288e7108a6396c0058e85006e099472380331d1a0674727800b1d0a18240288e710072009401f81071d2100fe32080511ce200942fb90330cc20934239903e8067002c74286931079009672d802500a2002c1478e84804b00cc0128e78806700cc428403782e203ac34a40338066391c01b817104ca396a01bc00b106100ce0058e85040600dc41a8032806f009473c8e5b00a239c401c800b1d0a080c826878323f213dc239824d006e20cc345803f02e2476c02c8e83108e03946d4405983a61f841818dd100a6018201fc00b1d0a080c0288e7100721e0c27b904d0cb247e201bc00b1d0a00ce0288e710bbe370a012ce5b042a20f2005c1fb1cb600946fd800b01be374401986d101d603ba019ce5b01be3744232845d1029002e0128dfb0016391c03180371c9e01447388e63040200cc22e8e790686089471640338016391c01b8e4f1cc608040128dfb00c607ec02b881d1c59009601b8e4f0016391c03180511ce2088c73182010f75002e0fd84971cf237740d28063006e393c0288e71004a37ec1138c8b00163a4428385230bd213ac306805f01f21f8c053904d006500960e8808d0c2a3a3424b8e7900c6014473884ed006e393c30987631c5a009402f81031bba01641d6803f05fa0c2425280cb1ba100960fd84971cf200fc3ef84650049023624b8e79042e119410a8e82806700cc6d4400b806e393c0fd84971cf2184c6ee8059075a018c0288e7119f6322c74884eb0ec638b4900800b0921018e0288e71088211143de8e7880c3393c74682ab103d00de0d080511ce2018c6fd80370eb6391c0308da907a6374404688171d0611dc72d819d1d1a03cc04f825302e205d422e881881e71d643ec869101e605c4220817480c303646e8806102b645f473c415b9cb612940ce8e8c80c7186c0d3805119f6018c2838061256e00f439091d70796079407c815b065200ac09d8193048a15342a2854f071e025c0bf840d05ea430a031c06304471be474942178446396a0e8c6f31d25018e0d38061007a475c031805701f2119422e802b019a3a0c0e88e7880c701848eb861b256e0f2c4068331042e119422e8e8300c639e210bc03d034e018430d92b7058e00ac8eb875b1c8e014473880cd05921f1c21784450a462d7461281af175d014602885f31d0907ee1178e5a80a301442308e8303f639e410ac49d0f1e37420fdd20508ae014474241a1842e396a031c3d303a1014603183390c56014427c870080c7398c031822b1cb5018e02886d100ba018c6e88e791cb603ac40840ef80c62052028c8371c8e014473c85f31d0a181c22d85e11cb637ec07781a11cc607ec3cc88390c62080c727819d1d1a1a4c3478e8323be05c20fdc5f31d0a181c0208e5b03f638b43ef846101be074474141a1840e14d2077c1ff045614d47314051906e391c22d8e5b0be63a146fd805103fe08541158e4f0a6e398a028c8371c8e37ec2f98e851cb6010422d845700a2398c10385350c0603ba028c06301ca36a406f8dd1011a022c2f0803503421f7c71680f100a21cf41018851a29a393a39ec91706ae1cf48b588351b86393a22dc5f31d0a113422a8e791d06477c3f0845b02e120f60758e82906f396c13281710be620c674288170d2b1a54741481781d6396a3e3d14d1cf117ce72d878f1ba2481473c85f308c61f1c40b4819894a39e240bc4a51d19205673c8811893a3a0a1e9c3d31cb51e3e06f8e5a8c4f134c6e542258c26016c112878f0fc64684694860c88b71a3c746428f8c560a3c0758466851f116c741828f1c9e080c72382650d2a05c2147c19d0c4e3a3414784a11ba10fde37f80050e09004e0c7818d0a8a0fda007c013001e0562407c03f102d102e98e831285930f2c1be82c70592029c205480787824582130c04504c103fe2cb80fe839b0f140e641a38c3a068a3c2c6db0f09122e2ca848a8037004c00d4269870a09a23adc0450eb50e2e397838a80b317d402c465f8702262226fc65f09bd1f8622d87e09003011468747ef8736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c2110c6550a49087e20284030a861d44394421b8e82175a10bc4b30b59084e2ca8fb084230eec11b83950b9d082620184050e7507be1d2905a81af15dc06b843b020621a495e87f283cf0e6492492a283cb04ec3f2809683a307440f241dd821604ea0dcc2a51bc506ae1ca83dc8353003c3ef41a781ca091404b40378f9e1ecc3e48fd9077616142b086a5006d0696069829c834320fc4208fd91fb64b820cfc6731f81062e30b81e70a65059e300821f10ad0096108880e802b00540124161802a1db2021c0150085006600a801880eb005403a415b802a0cd20abc0150919050e00a8488827700542d140b3802a02ca004c015001104ce00a831c82630054175412b802a0ba208ec0150535042600a829081df005413c404f802a013a06ac01504e1004600a8010814f005406a408d802a08c203fc0150459018e00a821a80c30054104405b802a07ba01cc015037100d600a80a6805700541104027802a04ea011c015031500760158015802a009c37c8034802b005402d8035069e04ca00ac06300720184332803501de009c2e885cb034e0694724801508321a1c966401580b600d4077807f002a06a400e802305c20f34177405b8072018401a81ff00fe03bc1b5805b075a181202dc08d00c2016c10b81a7007224d449d81d50cee3be2046c027006a016c377824d24a2007403f806103fe005401380350df2022c07785d10b86198c39b808d0b2213342d3857307d902360308039034e06947a68ea904063bda02dc05b00c700e43ae405b803a01fc03081ff002a00e4013803501de1be4332836b0ba2172c0d381a9034a008c342872f0e460bbc3194035821201fc01c81a70356016c1978035011a018a02dc07f006a0f1c1e68062806b00e40d38061034a1ff401386f3021201fc0ff8015003a3a7c7778f230116118c22e811d08823c5401a920300b61b32084c039034e01840d287fd0dda009a03fc039034e01840d2807f0ffa07fc2e585c323d501fe1b0807f01df009c030803902121be4332407f804e1be40778971004e1bd40b08039034e069403f815f02560b7437783571d2a38bc7578315131504ae0308039034e06947568efb04063d42084c02700720fa430840ef82be04cc07740f3830606141bd80f18a8a0642077c3d7004e459439b407f80c200e40d381a51bfe382c1018e14804f00e4046802680c70184079889a804f018401c80270c7100d60308039034e06947518ef304023c5a013c035004e01fc03081ff00c605841b5407f80c200e40d381ab079a0cdc378863a804f00d403081ff0072005401381a502ba03c41a78321064e055c0958d431d6218ec7b280ef0e4201fc2878f4081e300d40ae806103fe0dac031c2f1059a0ce403081ff0072069c00e81a51d623bfc31d82131ec617ac368846308ba3d942208f331e8213ac0a1403580c207fc01c8015034a386c758863b0c7200d437b86f11ec63d9416e84ef0bd61a7c35a884d10961da484480630fbe38e4078810880c7110423190dd1e65018601c81a900c6069400b815b00c204c40cf80390ba2170c0b3893d0cc61b7a0cfc59902621cdc01c80830eba17442e5801d004e45943c281590d0e067636c925082f70f047f1415b80c2018c0bd8575007206ac0d281330cfe0ebc17d835502b643da0bdc131136e00e41a3816682eb15d47f6415b8b86174401c83470cc6132c1f68f5a826300e41a3823280c700e4031813119e60f1c308413182ea018403180390262397401c81ab06aa3ef40b3413180c2018c0ad81310072005401381a5025605ec1aa87370f0a14340ee86ef04cd05ee01c8e5c82eb056c44d4131826200e40ba87470c0905d646d80390ba2170c0d2893d0cc6195c2d585e482b7020c03040638072018c046c6d50465018e01c875d011a018404182e1026617ec33f8063075a06840ce408d80c20f5c098864280c305d44898061007206a40d2875d02b624241dc808d118a005c48282370f7e33c43e58fdb2172247490480b7075e067c9b0890c811b05d448980390eba24241dc816b02ea244c0308039034a15bc098808d125624143df8e41006e1f2c129817a82eb00e41e3861100c233ca0adc039035206941ca8397120a005c462408d8732018401c81a508f20f8432587cb275a097c1d888c480c301840ad8913120a0e540468039026204cc1d78ddf01321d749048909123a08dc0ba415b80c2244c0468fd702610186030808d807206a40d2822b018a0894489872511061d7400b83991212241411b808d0e12165c1d78fef121a10a4488937d21ae24843e585411fb6056a046c3b9011a24ba112c22b125600e41e38611044a08cc05c80dd123a12dc699422b807208ac48983c70c2215440c9422b9c8a24bc01c85cb034e17541dd88830eba0e648e391c51212244437289250d923acc6f58d3f1dfa21e413e87d0844b00e40d481a5231a08ca046ced10cfa3f9201fc3af241100e601f85d10b9600e41578687056a170c07580df0cc602347d98fc1094237d2046c039078e03ac0468039056a0fb407285c30ba2198c249854f04d9023601c80df0cdd00fe2e885cb00720abc34382b5056e170c1f883ef07d60234331822b01d6039480885c30ba2198c0d38557044a00fa115c9051212195c33b8d892021089624983ec8447195c0b441db8e5e) (ReplayFast.packedGroup 6 0x230444e859707aa08c40ab88b50762160444393d30cae0dd484142318b2e024436c84d7045f0c0c28e407580ea044c197822f064e27b44ed88d30a4e2782117c59d0b360e0210fc3d502c101d6089821f00ea0cbc4fd88cf054626c210fc11309c2087c11788d3244e26fa10fc113054601d2044c3ff080a1acc849880309e501d610f8075046227b44fd842b0a5a261c4ea909310d61d441878089126108c610f80750ac21014201823113b603044a388d313e21604149885f0e860dd49e94231843e01d4296852711a627344f0842b12fa424c4358751061e02244934075845e234c4f689bf13f615ec821852d0fe202b44ea810b00e908be11888cf1402149c4fd421f89c215041f541138226087c293822f07a60fac2b08585096e0cb21f5c32f13b50f4e2c2856111520f4c2ce832c87a7149c4578ec3112a0e7c346422f843e14ac293920906f602dc19388af1146088426491272175087e10f89e1016e15ec3f4822f1169087e10f859d0b0a0e062b0832d8caa0ffc202840308fa1e5c43383710e21087e10f89b50b0a1584200840321d6278425b9225104620947ec87f51fb63b4425484a72172257c062866d2166252a10fc3d70b0a1c542b0821f011e1cdc67e4231936a149c4d84113846203ce1e980f2812b12ec2cf40918b2a3b0c26b8579012a3f7c0c384fd030a1aec1bd838108420cb40c8809100c102562ca84d7022604941c3809500c2007421b8212870f165426b8579031e064c2048061070e466a17cc23702f508c61f582f9115215841ff840304623f640b18ed1111d0fae17c84b711510be690490eb06f60ebc44e8895077616548e492c70326226417c833b0c4622ba1f4c3b11f3d03ce0a591c3238a03cc1c1837b019e061c9c9813a87a7045c08583212389093e0478099016a0f4c12743e5811e0cec45d8fef13350f4e32e89508797010c0c842178e62085a151c4c305450f269bd90b886ab13740a8811110750d1e2008403097e129a1a1c67d1da21fec25843378802100c2c184a8849f0ffc201824f26d10cbe1f291bb06fa0dec05780a5065d0cd604785610ad6279a197d28b0642013c0c643298642004a138c3ff080609c2193c57b016e231c117d371021606241bd8321031a10240a3822f009d0c8606783208647471c12e83218196007202ec05d03190c761e880a703190c5e12e83cd0af206340c9814f0a9e04ec0f2823284bb033c12e42f58712025a13cc0db078509b61108e44846700e48c3422f8a9e0792110c0cf05f1086e1d583c702ad03c61e380f10fe1085e0a6802c83c71d3492184b0811f08cc0478217045e086c500841511e5023e10b822f0442023c270821b03c608cc4e68a010b1e0f2417a85a9235646942b9897d07522784871894a846708bc11081e3046648ac2d6831d114508ce294808e842f023c10b823302ca15a429485890412201411081e308b204dc132898f1dc2228a119c2170442050c04781e30a52238a10bc22104360c5c10b808f0802100c0b285690b1608243fb8320845f1cd4110421784421cd410b4221811e086c13681e3134e14a44da408f844209b404789bf0bde26c2110c619011e27ec11088ed0e66163c0b2821b13e2441425985a90ae6276c2c382328443023c39a816b082a09e2047c22f04da0c8c4d888dd04da164488a84b3113a0f948dd822106f6446404789ad03224dc40274323845e1cd42c881431d1223b2190c673094d0c5e0a188f2845f08bc9158317220a0c760718812862f08bc10d81e30c320bd44e3422f843609b44da858902ca1014201856f0e7621c49168e9712b1088632a8221045e2374832893e8437163410d85750b521cd42c6821b0aea169c259831504da26b47eb893f04cf1964117c3ff080615ac82790b88457162c3a1421b84da086c11585ed137d08ae18a821b054227b448081e3045e275210dc58d062a08ac10d816506ea099c474421b8ce6162c20084030412086c3fb83b5201a12c218ac58d21210c0e7228dcd0edd0be60658039118d0b8602d801d084a13f2136c30305c2078c136858f0e5e0c8c74489c313b6234c29489e084db0b840f182f90ae6270c13689ec86070b8445484cb0ae6078c4518fed060509b625e826c860712f413688c085f343dc17084b3099627b4136c58b0802100c13642f5915e14a445a4291880a100c14842eba272147c36e830285d345943ea925f0c890a8e1ff84030545099e20084030972162c1338fe085c30ffc20186550ad60e648af88670f2e12e423e42ab880a100c2c48ec11d65086e20284030b16086a110c3ff08060882117c65507fe100c260852483c7164411784cd21ee1644365828f0d1213340f1855b0aea0aac4b389ed05930e6425c910285571014201858b0ce64c54438873b02ca35d425c88e885470e642b582a2854b0b044f442a38caa415206bc41d01ae1ab491e85530c9617fc85d41e38c16078a14dc4b91d8d0a46768858b1d8109c685c865d049f219c3cb848283c71334138816b0b223a5c4ac828f137e08bc4d681e3049d0a3e266882084fb1ab4388864b247909e60a1890084e3445446e426da62a099e3398eda84cb101420086c90a2d094e32a8478849f089446e423387fe1014201856b0e8608c63f69016845f15cc834422d91d24be4476422b8ade15ac47442258caa)) (q (ReplayFast.packedGroup 6 0x147e36e86288a3719dc24e45178b063e2a171c2e304dd090e8b982428a1f4b7c95781948487090c343450d961214b458b45019dfe3d4c1018eb089f3151c2a2880a89ef214c28e428d8b760a32279cdf304e513be529852d149d090619b8a9481570074055809681f7090407d44db89b61aac939802289db1ec425644e1874a1382275c3a52161138628d887088cf010423344cb89ae1474036914a898f4bec31f930889634d34044c6dd011102fe21280bf062512a62c2909a85d7052c2ca82ea894b30a458481051911090e1218274894319549b4449d8b0614ba24bc27504e601240db42cb8b7616fc2de82cb219511de2e384770d0d123e32a869a854b0d3c152448d8dce1bbc17e42e7808a0b9a244c3bb07824f2a241c15500c206dc04b447994ee0cec534416784ee059c13a4477859649ca084c1730ab1022626b81090112108c1fa42058a92025a05dc393040902ae05580ba83cf0cec35981e688eb0f0413341878cda0672021c3b10af21ddc021818681f702ac04b85490eed008601080fb10c511963398ec688c745641f6883288bb08ac14c40bb8176007222dc677223d115e33b852e88a7189437243f78cb21a6a0c5c6ff03161c12086c6ff07ee043438244378c964a5a215cffb177910a6339822286eb0eec1ba4421883e0c4a20dc3b11c651066339832c882b44a43e9440da036424a202c5610b3e411c85c440395a62bbc0ea8aac8803195432b8bb687ff4cf472e43ef9da22c6a008c0110b710fb6008882e87d7090407743e5878a0ea411f917b0c9107460e8899487a715cc2638fec87033f6c9b4838121a90f2e1cc83b907b61f2c9e98657046e433c1c0c53d0fdd0dd61dc8c0886e320944169325279d0d1e2c181e284470e8c11143438e62053219bc39f0e7d09f613e870e866b04dc8c7432d8b0a45ba187c2c100cd07d68cc81f500d6463a155c67d05f106ae7fd874903550a8e3988f0c8523380c8e542718cae19cc25f8fdc84cf19f425b8ed884cb103c280424f87763f3c91642318e5e3972115c0fd0301084e1dd83952561078e1dc90b6830301ac0ac417f897e055e33993b0824b15849e9411b8cae0e8c25f905a806707247008032806f00dc3944119854e0d748764113873242c2056c77f0f4a0edc0ea92aa811f15dc05984250fe5017606291c48023004402e856302ca160c0478112814f1afc97d408f802201740cb856302ca023c05389bf015a0a444ac40ad880a100c02e801123a220142c28197113a13ec0b1849b026e26d4132898c814f023c008805d0ac605ac0b284050806029c460858523a20a443a08805111e21a415786cb09f6058c21d854d0a8a04dc45a86ad04ca055c44c83490879029e1e3801100ba158c0b284050806470c1b380a7015a1d0443b88691ff606f44aa922d126d02b602e85810b0a2802053c3c7055e13ec8ba80d30936051c1bf80831cf9023e72280c500ba160c008856302ca101420184bf1b960cda044c6dd0da6008a02ec08f117600442b7808f014e004404489b900ba28141dd8165080a100c3a088770e3a02b433e8962815b023c02e8a05002205941e891c313fe126c0564089811e0174502858b0022059420284030ade02243a0885f10ee48b48968ffb12c6266c4a882af07520f0a056c2ab1335029e047805d0b162812044c08f00ba28140088165080a100c1154075879e1b8c396405d811e017433683d500ea161c4ff91c3117501d6008856f02ca1014200840303c61d1202ec08f24a21b0c36c89ff0b0e01d402e8677026e258c06984a280eb00442b78165080a100420185870e8a01743a68137250612c202ec0110ade059420284010806106a008c08f002201d44fa88fb00ba02244dc80a7030a060c2a283af13020f9436589630772188a053c08f002223ec03a89f5020602b44c0811911750226008808f1176023c00888fb00ba46041e390410a8a064407c8193119e045c0538a0480bb023c008807513ea23ec02e81030302159c45d8ff50112260205ec3c70b2a0f2c40440ad8ace022202ec08f002223ec08d89e70af602f4056818706fa0dec45d804f257e017208dc011011e23ec04c807513ea046c05a89508237159c1384075811e004447d857902361fc44dc8185118e279c19a824e80bb4dc40568075009e017208dc011011e23ec08d88ba814f162c047840108060314053834312c5010e0bf8125070e010c03f8069042508b626490ba841303bc0c641958b2a01840ca40118ac2160c1188011080a10042018267068e1fdc3fc87ff0e9a1d2c3a887ab10ea0dc41048901045a233415188dd21ae234c2cb8e4522ca23cc7f780c5026e235c143830b0a2d0a8e2c182310022101420092270b2e459447981370a2e1b0c22f422d8b06099c1a387f70e9a101420183711fb608b2104c71d06ea0822116c01104620f448e188f30a56238c29388ed0e1e457c35688e9045a48e42a684d9023e029c0c94267802219cc33b89010c1e2332118c01110fd055e0ab88ae8227082425f93c080eb02b405e801c805b10742648553091d00460898075005a004446088af0542055e29388b4802300b4460889d115e149c45a859307aa47249638899076e0a8c45480110a622252016cec302ae2304398802c82af055c2ce88c1272209b444382671151055e2b084050806) (ReplayFast.packedGroup 6 0x2934062867708d612e481886970956103c315842f088e22c453c41db94f619547eb866703b5016602c8aa115062a541cc825322bd016602c848d150229ec7eb8a3b2172219c4218fd714763a5c0848a4c891b01644248a931fae427451f405980b22a845418a95143e0894129c86b0ea2429474b8a5880b301641298a8114f6284c112885f1fb23a5c8e48a4d253e29fa129c39910922a4c74b91c914a22a442c4824e80b3016453d928f1529016602c8a83143e29dc1db856d04a501662b58655091a01622abca9d1d2e295202cc05914251236112886b0ea212345358a75214a3a5c525448da27a0892184d24b15010ba62cb83d50e0e0ba2177c29316f1024e1d7870707aa165c28f9165258e391492f800f06120bbc08e8093068a12349284123a2ca0974722814f0276048c190454b8ac24da229bc6db24a218dc31082c1079e1c1c145452f9776086c60043db874609c218bc67522390c367688be885cb091400e4205872a0ee41ed407f87563af200dc3af2622006c186813b064206242a282048073097418b80cb00fe08cc01c837d015e04ec0778fe685070eb41e6834f0582422c98882fb24e60714141806305c907662ed81d88a3f0ec428f418187aa1c1c11f92850552034c39384a303020a62290cfdb269d147e05a91651c8a003c013818289230ad44b443eb81a61b2c12e84fb0a8a153c0a781e5026506de05a83b1258a1ddc0c1825d0a9604440db849085cb0fac17242df872606bc340837705bd0bce2c08336839b034c279401785e6073400b420f81a60abc1e383a9047e192485987890a2e40ac8148229041e3b3228dd201031d13ce1e68193031a1514279451781a64acc27d44f99d663b4456444f384ba0c5c0a7813b1fe600f40c244e7897e433226dc1af04a900462ca86cb002113560d78ea889530aec16f4477a1722ada00bc2af047e005a225c3ab155243e409d42f3816a080a0e3c0ed0076030a008c0110542071a10dc677044507de1de82fe838f112c0fb81c714a107de2258a94838f004422585951da221c47ed81c7142e03ec10d82f2838f00442258ed110e23f6c8e48809078e16540c881510642031496383c123e2192c34482930fba28fc21783a9056a485c01a844304e61be4377835d06ca071c0fb851f09b61472225c44b14b2112c00884c3239220240628ed71495112e008844b1012031423a859504362a6c07d8a690cee15a424e4173948e19dc0b9444b80222024062844b143e089442f87f50a35112e40483df818a11d2148d0b90cba026c1484017875602d400b8fd323010d661e09388868f0ea415a83c285e72a3c8498a6085cf10d427c42e38f861472165c62125010a9e15b8358835314bc339867714b1042625c8108815706dc05540ad867e02b2016c5770059057e0af81a885070bcc173411b8b06046a0dcc23f0371080e324823f078a0a9c1d482e283cf0e5414141d1874a112a0b0c3970ec9056e320815a8003080c00040f5818a05ea021c3b907763002008c4bf002100562af855d151d00460088a51008600542c185610732078a008c011002a03d429b8a3481eb0054021855f0b06489493d882c8023005402180110abe4e4407d91c901ea4f1c0b08a531492079c5254161a39203ec2af85830a42489423c882d0ea20e641ef40f59bfa152c1d880b50306472407d83d522ca39140b0819d02a2012402582cb08ee13cc2e280e30cc20742008c5570a0e0d1c2af8a0d111629640b2858308d64ec425492250cf219ec41188250e861dcc7ed86a11f8e4da495180f50cb6139c00843478732157c1a343f7844a283213bc3b90f7d099e98a8ad682274c5452c41098cee0fda008c4d5002102467ed8224802b15640218595239200549e3811314b2292c2c180fb14920cec15e862314a6135c2bc83870122173406780cb00aa0422089c015008615648e48113152a29bc07d8ed114c221c443c833b1fb61d448498543151e4e4451f41138086472400a93c70ab215842ca8113070e033c065807f04660dec05780610321044e07d91c90b2a099c0628193031e0dec1c2815102aa04ec102818300c2012408984791da221c47ed90b926d2192c13b8a39067628da089c3990792435c21c811284cf145c13384788a2f0f24133811394ee29a454d8a470d660af41d880b5227e3b3a00ac0430ab2472448f819d1c8a005433680c501f6044c5298a510a2e2922089c11314de2a3c2c6d37d14c1145e28b8569a0e6424a2acc043032e285c50685830732155c9c68a1e8aaf067433681128a870e5486b43c987320f220b9c3a32161010e2a180fb008500562ca84d70af2024402a8559070e032c06781730b6e00521c3c5790b2a0e1c0578408808729ec0218a5d0b060674722839f0cda03148af8355a0e614ba07dc59506aa03ec05780a5064201840c740fb8b2a0d54091832900c20c841024043a392165453d8a4d14d62a0c1de85830cfa1c741338871018a3f6c0c9818f21720dec0a88155147604ec02180fb030629f408e909314b9150e2a1819d1c8a19b40628a7b1426145c1d293650fed150e53d8a4d1506284c2a0ced10a7b0e949c544838642120a091c3af0246060a0abc56102ad14de2c18404840b064c1c28205081114d6339899c8a1f466496f92d10a1d073e88781ce8a671584298c4bf0b69))) (q (q (ReplayFast.packedGroup 6 0x2ee4933866717fe106c64d87370cea1a247e0441b846e0ee4722916524fe0314067814118a60bfc0d48b0f185e04ec8b843f7867e2d9a0d4c39906760e049dc40f59fde471c2bf80f48217005c0d483f70216457c42f8fd90b164e345f78767093631dc7598c4282170e7c1d283a3183e2bf490d8ba6815737f41d8841b016a15240c1810b016a0c84194814701550fde42481a8879f045c0c2438b87324e321b7c62f18c90db60d78eaa8623134c760937686130eec9bf42e9867e42b2165c0c502110a2e33a8f608353005c0d48c7b05962d54145860f17dd0a2e33b924311a649fc63b8c430b0e075414542cb8352005c03e8c7a8563115c839934e84c3411418d41a9802e09840d4429b815a0cfc2e0428b850e388422b426184a60984137c23f0552126c1e880830a2d09861648c0a84a739148b280cb00ee013a118c3cf26a901f67229165019e032c0a0807c8353005c333926703521cdc5e383990ad636347ad823118160ab45b7849b18ba4d0419f906a84630e648af88670f42217c1dc8237079209643c385050132026c1678b1d22e230ea0d4c60f035101c6038801c835306a4930801724ce0b245bf8be3072a15ac9b4886b0ea20f7419f820381062cd20d4d27f002d01f603e801c833f02140fe4143879e429c42282cb0e5900c69978c3a802f067c0188017028648ac74b80c50352285c52883c105fe10bc51f41a9a456031474b81a883b70e941d18a0a833f067c018801703b610bc74b922b0cce19541508a590d1212e433b8fad01c63d520edc2a11529067e0188017085e067a0d4c67303520db411841a98e2a457c42f87f5035106fe1cf83a5141d067e0df8031002e1cd471f81431d2e199c0ed86550e2a1a240cf41db947e285c5288807145506fe0188017085e00c400b8143078e164422c8e97258e1cd43058e3f029a076c54a8a3f142e29445158a61266a05941d28677046e06fa0edcea70ab24cd4007808a837f0de453740fd8cba03f485c4175a58642e207ed23f10cd00c600b803102ea29ec74b8fd714a2285c1dc83970cee03f454a8689262a21c443c8fdb0ea20f748f8843b0c961ab40df8a6f067e0cec51586e914c106fe3568e9714a20ee47eb8a17072e0f742c883cd0506445c0c88a6101960b6400f80ef145606fc1598eaa81fb3a5c52885910e0e39148b283d50e5e0e2c067834524263a243548a6f0dae2a3c07e828b0b1905d60ba801700623a5c7eb8a4d1426076c2a08a8283b73f5c509856d02ca3a5c52685911c8a1cbc2f680c51d1229fc53e858708d6076a0bac031002e3f5c74b81750592296498a88711fb60fda0bac0171fae3a5c2c8872f071617b41a28e8905d2156c1648a0d0aae294c235858702ca1954130410988d619cc14d4049a62a287a018c0171d2e00c453d8a3b149a0e8c0248a8300b3162c9c640499d2e293472280c509724b9a018c0171d2e01241cc8059147e294432b83b9046e042454a867505620684537869906221e743e4885f237a1e1c2a18ffb0e1a00c4103819b109e1e0c3be41099d2e29441dc8e45018a19dc17f853b142e12cc0ba4059802e195412982030732457c43388430caa3a5c084805884a7005c74b8253059228d2129c0171d2e094c1cc915f10ce1e5c32a856b059209bc50642538716094a158ce9714a247241e68a91222e162407a42038406291a137c09b090109862699082840746cc51d41ad8b0e11ac25a892880ff0efc3e24017861201fc1d48a9300920ad415883c5047e192400b8339143a15b432a83a5044a219443387910f2e120404c816d0b42080c1378a67035a12a413042b1861201fc5498a570cee12e41e38655056a42c434d836f06da0e7c41f8a670f4a0d24158859280ff01fc5508a93148a196425c86730ad60e8c7ee407f9526291432c856b00fe287404d858f89021e5c43391f080ff163c184873100fd163e5228a57152619642c78a1d0ada0e8404d82590f461e6c24045939462464453a458f948a295c1848217154213c4549457989724572184c57915022a4c3078aa107763f844388fdb061115e65408a5705922a4a2bac2bd063115a652586c914a9157650886c9143515665238a69143e438c54d44ab94220cfc5044433874a10ca246c3af245e044418bc13b0311098e8e48a4a840b0ee419d82bd04c60812108c33b057a08420e7c2ad1bc504165098a7d020a297202cca4d23662962024c059091a2a4c32a84ab0092199c52283a321721cc45508e55055e0adc52b8a3102430f0418b40498aba01641d4848d1526195415a80b5002e060c52b8559154219d402481211cad0126139844311be3a1c0248365039d157602c83a9091a2a4c50e822510be0ad47ec855915420f0c8968a748ab3016439884ab891a2a4c32a930d242e0162246c059085e199c2468735246628fa246c059085e199c39a925c888f28e40ea8a20885f1cd490b423188d60a6a0d4d22b018a162c0d441db8c4e115a02cc05903b608c4549830910d61d44852860f14ad08c60ed8059085e0e2c2c78a6f076e0f5474b8a51222e064485280c5026e1f2405686770f4a28ac88f8a3f056608c2217c0590716076c1cc915f10d61d448528e9724d2292a129c72f068a17b42ba82e883b701645408a7b0ad619540ed8a13044a217c43387f50f2e210c1ea8e97222e) (ReplayFast.packedGroup 6 0xb5416e873902fa08f404f875507da075c316820c81c701f400690eb055e0adc0da8145056a2b0c5bf8bc71da221c47ed91f10c96424c5df815d01c6036c1928053097a2ec20aec07d001a43ac15782b7036a4d140a282b516fe2f1c76888711fb6424c5df8577165a1a241e381930a9e057477583f11d720cf452291c71735057689a81ca828b05140ae8ffb023e217c2428b6e82bb2abc58e81af1da21e7c3c34145966a302c56a81af1dbe3fec1b990aa823f0e748a0402fa2e616ec819400d81be00bc03e800d01822bf41598b550552307c7228c7b0e6e2fbc33b86891da221c443a8fdb1086424c8f88c730c96047c25984c906de1a7208fcfb70fce12f420d400d81be00bc60f8ba71c8a31ec39b86570ce6162c0068b55055a2fbc3448237078248b46c9810f10e100360178c1f174e07fc0d782b902c603ac006410f873e4d8a05fc39f1fb6121a029c41d00a642ea017c02f00fa02fc0608ae3021e299c61d82a917aa0ee415980b9073242b47f0916710e2471c7f78fdb01c647c43259084821f00bc05f82a917aa0ee41598b3f0732459409b8e45018a299c93f9167028a305205fc02f00fa2e3405f810f1ff62b8c1938a66821f217c7ec860f262a30ea05fc02f171a0e6415c8bd5077202fc0878c3b219a12f40438c26821f01f432b826d1c8a30d4062856708b6218438840bf97aa0ee45718ffb10be02749b58c3a813b391406282fe80a711b41899305005900be03e802f05660304029834122ce169c5184053805e0aa403e8161013a0e4c31183dd0f963f6c3e480bf0e6e014c21d91f10d5a192c08790ad1541043e08790ad193d043e05c82a90d124d147bb8dc902da3894087815d023e0c84074818d06f60e140b340bf85660aa48b285931c8a04dc06280cb02ee47c432587e70336295c5188a99015a02fc0778a74833704dc93f804f084a066a0bbca1d24fe05da0b0c02f0552058404ec3bb077202720b0c02f0552058439b8689268a3a3a0b0c3e30f963f6c84987730f9201f415982a922ca164c09b816124fe05047228321018a05dc176864b017e066e5b68c05015a31620bbcad5155e02b45784161a1260e4c50e8a9905da058496787530c961ab4081817724724c744158a8a805f01f401782ad0336068c8b3419b8c1e0e4c2b686570406014c46381030416066c1ee420b8f921f2c7ec90490f5e0b7c98a8b6e8407183c0d5819b87764d0424d8aa080a742b458e402f805e01f415c81ff04160cec1ec859b0cae080c0b583270336295c3bd9323046e19dc34587a710820a14144805326e6468211cc40d0e39080e1ec833b072608e4090816515e2080c50e4239a6de295c101d27f0405082e1c9820b04720ee486b86230f921f2c7ec82cf0b5108e61938a568417166c1c9820b0772435c16787ca84172b540d583bb013b498452b927f181500be0178341013a0ab4069933b22cd027603e809d064e295c1058a44813b02745bf92a51585027604e820b8772429499187ca813b4dbc52b927f049d00be1c9807d07c61f2c7ed909305d60ab401783270c1e1cdc732836b00720fda017c3e30f923f64017860f0b4500be1f187cb1fb6424c3e688430f2a1ebc824839308e6195c1b4870d155e23dc58a86ad0d5e1ac40d782df04ae0954081802f047608e491c809d160e1d5431783ed26e6082a175c3e30f963f6c84987c91fb20ae41c082eb079616a65df826d0b474c545e342eb980a09b417543818702166e0418a4487030f2c1b48ad4824308dc32b8120859f195c11b83808243048416787eb1b5d15b68568bc685a308841c34121a28e0b4497f825480fb06d4090807d056a0abc15b8b2d167e2d9c59a8b6f07360162090c1b5024201f415a82af171a2ee45bf8bc7073e0162090c1b5049a499c03e82af0b3615b46178bd518760e8c09090b88adb0abc12692670cce06bc2d1833d002e15b42d3c0df238d15b65f1856d18a5168e77383f11d6d166e0ff872a8b27038c722458d8b8e4614360456d846e041a039c07b00e600722adc2b30ccd070e05881c28a8f036c722418f801e44c20a2c0ad1fd504c68e281450641040602785470a8a06440c78383019e0c8409881008ab3020c9874557858e043c7f3400d8e560032254c3cd04ba063425480ec8a870d64438912c8a830e8432c809b08ae414412c44b5981631740ea8b6e895f135c21e4209879a0822254c14f016510be264923c88371074632424781a60ab40f481cf25aa0694123902c87ef3f4464f41cb8bce072c24a41a381a6471c3658a67068228c415681e9039e4b540d282470345080e8e380c508361f241fb83d9238e031420d87c9085e2f5400f820288b312f4257442f9fde15fc8e380c5046e470461d801f01062dba20dcfd90f4a0bac1dc845a87ef0f7486b83bb1815093e950824f238e0fdc344867701be395a127caa1049e162495640758b8e01d2127ca57049e2a821fbc395266d0bae98a8c0a835b4ddc3fd81ac82170bac8e2407d802e042c636839907ee09bc5ff807d19361cdc33a841b18a61a2498a8f6110f20acc3a88b67067e435a20dc26f17fe326c33a91c70d12037c7b0407d98da0fdc1378bff073239148b2927f00fa031409b8c5305362d9a1fbcc6d0732199c933841b0c1e1d9c24d8c9b0e6e325c6298f5b06120ab41fb441b98da)) (q (ReplayFast.packedGroup 6 0x2ada180caed172e201c5a342ed878216141e390150d12018415381f5056a489c08081bb0e3a21d43d4828905ee12fc17642f79732201c5a442ed86b60b9c7b6830b1e110b9e1e380eb20290a261738ac081af0a2409885990e6e31e406b852718e90a262cc87370d1212fc09880d7051219f42cc8fb7010a133a144c67d05da3edc264828885db31c47db84c90a5a318a152cafb0a4e2be2144c5270a563182044c04701120a941448a1f1da221c47ed83a7078e0d741f98293056a282a173c40326a50a2615282e7078e0d74248828885cf0f0487583c706ba124433e8223065a28fa152c2a514250b0e51d82bb8782067a152cec30b3203ec12540e9802202f62bd87f1017a0622071c46b23a2023e28484a68113011c0478a831da221c47ed83a50b06166439b8689271a04d47fd8a7b099228ec9e68a7909be14ac0448a7e811f160c1e383a706ba1a241f982b505123b444388fdb011e0e94149938d147d023e7688875108619f41d383c706ba0fcc15a82a70ac605941d2808f097e086c34e8a21148218bc2938a3d14861324152850f088e3c22047ced110e23f6c38786ad0e22192c1e083a7078e0d741f982b5054e160c04782c301d21f04211832124d6063415d82c1026e1ce411b8a39088e038c52142898436291a091ceb314d5023e1ae83a7078e0a9c1f982b505861afc40487c10641011e023808f05ce0f542cb828911a649fc8b292c717a62f240a0858105da2b1c09d91bb02450bb625f83b70ac606c2173c047011e2f5c1dd828905ce2b1c19380ab179e2dc4175c65920b90b9e047804703162f5a144c08f008e2922091c52717a1023e0238123011e05f41448e45018a0b2456e80ab0cee12fc29d8b868513048c047804702fa0c9c33b916502823914469839902d2192c12a813f95c214ac56d408f8246011c047817d051205f409f83b915ba02ac170c30120b90a261448c390a560214614428981e6471457283df15b9023e0918327008e0f5c2cc87370d12023c572813501d60a2a047c689032e1a8a02dc0cf01964a2c02d808f0641048e0238123059229820e1c5970e0e135c323846d0db20674343861f0a39067e2c286750cb23b9209fc5850715048e0be8047141e0304031c21b146d011e0238063027e070c080819f04a6048c0b3cad30a4e2b42091c19f0246149c0b341c3827e070c5068ec301ed070e09f8197072e29444a28a5483473acc525413f82620042031c04700c604c409f8253007e2b4c1eb85990a4e2b4439b80d6827f094c098813e82cf065c2b1817f181104fe344819707ae166439b8e8f0376035c2938123832e158c0bf8c0681af080c1d681a280c700fc0238a0d008e018c07b819701ae13240898a5481af295406b81138a56293a07bca530a4e2952031c04700c61c1c2ca86d9033a029c0ce86d909de122c2648249005e45cc09f80b9086a119c29191830905018e0318fc70206059c0cb811309c2294a031c1970ac6467a030c3cd05820d340418066808f018c12980470022158404982e10592285a023c123017203041d6859707aa1c1c1dc8537073205f40238e4522ca4b1c06280cb001e19dc0b482f70c9608d429f8289095603da023c17d0732158429b80b901820ee40ce866d1c8a4594065816900c2192c0e1853f0b2612ac199804685c3065c0bb42df89924c9a091c2df0022024c17082dc8127048c04942e18ac20ee40cb839707c21f2c7ed84a127a628fa16fc03f02fa0b7610d8a0a85a7088c50542cf8992035a124c19d0db213242458255094605540598313083e0184237827f0492124c173868684ab1324067832101661082053c647014e132c3e191828477053c6d542278772004454a8a9f143e157c26185810363065c9db418b872e089a0bec397032e06c2031c17d07ae166411d819704aa04040c5836100c62bcc39b86890cee3d847bb82b3067e2ac20c5c3d70b321cdc344836105163b444388fdb0ed61ab40c5813484ab08ec0cb82550476065c0be858507320b3c00882d3036e0fa405a92c502220b5695c832885a74e3450b42cf87320ee406080b90b9221c443c8fdb0ea2152c3b583dd0c961ab429f82830955096e27c83ee84770f5c2cc87370d121a8a044c5950d7e12c426b80a7011213dc37d41158d7e136408a8ed482fb05f40cb823b0202096c162c21b1589096e11d8197041a04040988ac10406149c55f425787de272c586423b832e08ec12aca1f01f63b0c127ca9f047b149c54d423b832e083450580fb1d86290c2938a40841b19f4111420b8ac2149c2958a1904fa2852101c8d9253a020c1fe41019fea45c405780a5020104c603b81308363158c0d841d78a161d0a0d8c5830361072e19f8308838b2b147598ab6836312fc0f14063875a0d841e682c111fa0714939806283470d8435f838d1ee61c1437f82c5263d066e7e88a5882fb15840bbd0b52149059e35f925482c300f4898415d94ea2a843648a9c828b09348a140e38d9240ea03ec56f0736026c03e90b910be21a4282874f05a5027e2bb82e080fb197404d825b2171003603e800d056a43ac15782b7036a027c5c68ae317aa2cfc4038c3a813f06d400682b7055e01f487582b508e605144a68b7f165a2b0c2b78bc7073e05941e08ed110e221cc3b98fdb0f1a47c421d864d0ca61abc07181b105b2) (q (ReplayFast.packedGroup 6 0x13ec0f5801124be1b2c2a2860f039e017c09941eb824a0b340d3804703021b2c2a2854d0c1e058c01f81cf275205bc0ed841d14f1076e2958a7e839f065c50584e7143d069e16681a58232011a0cac47124f906061668093008d02c641188251fb23f6c75980b082bf02a403941578746444a092c2cd024a011a0a9c655177504e65d18527174904a680d8760824f10cc412406580ca4c0a092c01b023313ec0a381410d96153c24d80d307a201dc041804f034e073a086c47715d50336008858315221b1c52140b194de42e451c40a9848a033423780a9012d006e16680470036043405882a9011b00441e8823f0b32034c0c08515053218848f9808d07a20eb411f90952536046435f89c0821b006c0588ec303b503562b1855f142d02c6166804707a2006c35f80b101aa0d3c0928129055a049a06ac2cd008e183c166804700361afc09280d5055a02c404983d10b3204a439b810c825315dc20e83f50aa615342aa87d481ab15dc06a84250252140c2a686ca824b0b34023860f0249049e0af84fa824b0b34023859901264baa06ac0d3058208ec0f88369003902c61b0819481270d741f3401b8036049400882cd008e160c15482af097e076c049812702ae008e1f08a4680370b34023812500360f4411f83ad212a034c28a813901620234008818105321884341870b24e64a14115831c80370b3402380d307a2035414c8125002206941af815303d6008c0ed818d0702006a0edc58303b5008e16680470022034c203858307a20a6431086bd0d72008c38581db075e06341c0838e834b0b3402380d5034a049420384bf0b0619b42b0859f104a209c7ed8843091e07b651f8ffb142d06961e883eb0a2d0356166804706fe0e2409280110b320b941af80d505fa0b3402380d302a600441e89201031903561af83e701a6054c35e86b904d207b431a80d5034a1cdc064870285cb0b34023860f05ca0d742cc92ea85cb0494178837f07120b3402380d300220e34935835b01260b94251435b859a011c1f380110b0616640ed873707d60d6c37e42f18b060b3402386ad07c60bc40ed86cb0a8a48ba06ac0d50dae484a1f1c2cd008e0f9c0088583097e15842cf88251fb6076c3b5812687c3101454a434ba036246a092c34b024a0b341ff804682a70ab40a9412586960b34023814d06de058c2cc824b024a00dc54f41258b32092c11e8527077604920cac0d307a242fc0aa8151032a0da6059836887b30a7414c861504d10e361c4837f07190f2e2298702871b4eac935434b859a011c307834a81ab1af435c86e701a90d2e16680470b320d2c1f3873686970d7439b42e5a6224c4a0e0ca7d217a2a6a091c1231505054e0a981c0839f0b9473e41c1869644420a9c1cf02a60d2c0a78245038200720edc1db07190e6e9008498871b158425f859f104a3f6c8af811b147d07060e0803d09310e061c4845c81ab0354928436f81a60f44154823f075a145405c909502710da6122827e86c3135c82f411d823a060a1adc5bf0b761b92092c1251481049e2cc8a3b0b62130c53d812704950b0e53d82c3150501c603b807085c308dc20a829283bf05942358ed110e23f6c28884e50875068e05c82728287149c2968bf4822b3f640d14063a13a2dea023c04700c604540a18bcb244e2f4c29580851799050e080813103be0f1c9769015056a080c0a182bf097e0b84293902116f50b862938c06857f2df40dd822283bf04c45f6852b010a2f9a08ac063008e292452683c7074e0d741a183f3056a04520a1cad708522aca08aca590ce6088c51a4063822a094c03140898b260adc9444063822a0d6c0448731242e018a08ac0890286077c08a821b037a2e3a08ac14303be022408a81bd07820b8208ac14303be06f4044814303be3b444388fdb21d6489c08a85631ff62e2c293852b074a2e245c28249899209f20efc08914d219f40a180890d12018c1d483c7056a0fcc1a3836503ea296c9438a22828702240238c2106b6050c5c180ab04920224023835b1842050c5c1868909be0afc60e852b03bd0afe0a584b1183614b40efc085182d050e2e4887510861ea41e085850cea25bc11b814303f62b6407a8285018a05941d08c0d238a0d8c3d681df057e307425f905d0d3a193c2ed852b08c50d6e044804714b909266108c1915b2160c0ac8c1d1da219f423584b702d321c443a91d10e9a023a0acc3df2389050e19384f11831045610d8ab4814f11a432340898112094c044804707aa165c96391650b320d0c0a180a70126284c1d285370cee12fc0ac90b1022a29ea053c34301f600440ce80a7142619b41d281690c9609249e64115822a092a0a1c3430285029e2cb8707033a1b6405343358c5e1a72199c21b15710cb690591f1013210da180c4c50b610a261de911f050e07545914143843628ea06bc34f0db6050a044c0470112035c14483c7202a0ad4913820306020b9a194c21b17390c0629382ed84362f02173c21b17890a261e390150d12018415381f5056a489c080820305da0a242938301097e0b9a17bc3c7202a037c8c742e7878e405415a82a70a4e19f41068b2903aa0b9c78442898b0a0f0438d88750f5206ec14482f706520754142828706ee031419a914e8653086c59542ed82020f1c80a82b504060a9c03082ed0d92149c18043258436) (ReplayFast.packedGroup 6 0x2b320c0c1810052007419480290302019c023818b010a067c2958bb2833f0ef415e8165073e1b120c5c3270589060601480670a5605a60428bf8803b471c12e81490196155c03b801c82cf2fc49138c0880b7470c8e2838300b5051e5698c0903162fb20a1c4d7021504fe0be8ae881770e4c09f409f8a562f9a033c6cb09f602a42a681470282027a014c2530052050c05d8067064e2f045da81598782106205dc0290286019c079820d0175019e0338139064e301c5bd8bfb17be0efc1754143805204e402380f30a4e050c27482e6828704e407982be80cf04e47f7825d079a0d5c2a2808300ce0df4163831682731b2c27d80d30a8a153c0a38141027607941e7801c81eb096c27c8ad2818f0ee41dd8ad680c72bfc7598ae68053094c08c802900c60d44044c3cd0471018e01481390232031c044814300c62fac5d182370cfa03d2031c047073a059403191c7018a3fbc2bf81590cfa402c1a080831651056613b87c90f961e941ab81e6828700a47f7857f0272158c08c80c700a2301c63a83b90362169425d8085094900a604480c7023204e401481390ac6050a05dc181193900a60b28047017600a463a81f117d500a6023815900520cec0b34029a3860e0c0a591c50ac600a408191a7026505660b28c071782081462d40bb808e059405d8c7517d607645d140bb82ca02ec64e8c57177a084460140bb82b202ec0b3cb9704262f7a05dceb31f9a02ea0acc17d180d04e6063811902722b42063c0890232011c81380c6826701dc19040c7818e489c08c813903f5031e08c80890a4e031c57d8ad31636084c560408984a6022203ec237077a01f2044c089026605640cb816702d2067c9138c91177a046415d8c02833f31a463891c50ece031423a8bea82d331d49138c9c82cf05640998089274e06040cf859d0232160423581671da219f40b4419f8a56021463e41818a5602146444159826602245858b1702b22c4c2958085160505668e28767018a11d4568413f86760c22099c089274e04cc0cb813f244e160c29381a502b214b40c0811921c6077c5be4181a44e021463f4159a44e2f148718c98827f149c09f8585033e05648e391c9018a31ac23a8bec82b301440c08165034e07ac5d2815916e907ae244858502ca3a6c3b887791fb21c6c38c86c30b0a312490884d12271069e61f8ba10a862fa20cfc051030205943b38c6b174a026c74d846b0ee21dd43a1879709c611fa0c0c0470ece307209fc52702ca014463c8ba9184247248e291c30ece0e8406283b503d62fc2099c0890266489c08c813f238e031429381fe827f02240998119244e149c5778b1b161a2b0456983bf033d04ce02881330302069c09f41ff96362c3423a8ad2827f04fc0c0c0890ece149c58d8afb161a2b0425b91b68267011c3b3852715c102262b08088824719cc0ab40c7a392031a044c12302660464028804706ce1cc41fd83450b2602242c684bf22b504ce09181330287160c0a1818103fe0bb211cc08300ce01dc163832283ff489c91688711fb610ac2958293010a2eb20c0c1430232011c913858303020f0429381bb0471060629382e68287094c08c8143180e059e5bd8047073a09c20a1c119244e02140a14133824604cc129813982320b1476888711fb604e41498abe82730b1476888711fb6424c02341338232489c0b34123824606040cb81ff0266234c0cb821b027104ce0918181032e04cc0ff41f183e20fe20eccc710f723102099c5830266471c8e480c503b208ae10d8ba883ff2fac0ff88d3277507fe09991c902f50606091818106662b2a0c0c123008e07fc8e391c924fe06020ffc12300a20ecc023839f027e1c1c722916511a60f5409b814102ce0ee419282bd06760f743e4877f06361b0c92885c7052907ee2938ad283b30f0433e871d10ea1ea40fd417ba7762faa099c583008e0e740b281d9026647148e180c5076a07ac33e871d10ea1ea433e817b046e2e44041828883d731145d482bd0cee373a099c1eb03b205942e48871026607c20fdc1fb027104ce042813283e32e8c1ac8c4083d731d42938c7883b30e740b28bf117b22dd45f58489057a12fc339912d10e221d43b9873910863a64128869a834f471c8e48181818a0a940c0816f10ea21e43d4875101060eec1c983dd06822a940fd8aa283032c5c2938b1a827f011c0638abf15f22c5c5768ad11da20e549e3833b1fd1031e2c180c715722bfc56582370ce6149c0bd805d15f5031e2c18047278e04fc0ff818102de21d443c87a910861d441c983dd06762b2455b867508b612fc8ae8237050a1a74063852d03b106060238393278e2b145798ad706760f743e487a508b6031429391c5163504fe1c993c7057204fc0b788790ea20f741a0833b154d05be7688266827f1a245628ab115e62b5c33b82371a720de2091c0510ece183c27d849b015204dc027807b0106048c0cb813318362d4463a8c7118820af419e90fa826714b49df412380a2048c09f8b6b15f217c458b41238a5a149c58240518ac20142024c197009101460d381eb059a011c0c081250c1e12fc09183eb039e284c53d8a831476026c339865900a21202091c2cd034e011c36585450a9a07ac25f860f002206040998a7f14f628ec091846b0cb221c4293878114fa11f4207816e8267049416681a7008e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c1e8860f018e08fc21682990a2619b40e9806b037a053c0dc80352655030e02380d9018605ec22540c381b204f41089165026e391406580c50b2e031c051801125de1cc422f87d7001e485c1fd83451c7e1b0c37880c303920ce43368501036228aa108c13d0b2e459406380110302028c5288a0d08d61954977873108be14940c783fb0dd6099209ec0c7078e04541088ed1027a21c4290818a8423060454a8a1f03db19dc275413d818e3b444388fdb00ce0ea41a383f306720d9433b934f14de15d451540679da221c47ed818105ba019c0f64115818e00445288a5514b204f49a78347022a217a06cc0c70422391406580cf04760364119423b9c8a03142c181a505620812108c0c704224e4401c81738b321cdc0c0868904762a540b98a5884770a2c086c10d14a108e61618a4c844f46d451a4211818e069410881fe842728ec0cb8a0a8423166439b93490349083653f81971435081650b819714f507fe1138a8283f7283c5308291146d07c60088a1b14860a440c541eb94da3acc54641e5948e290c51d85af147106f600881e5032e2a0c0ef8a6b0d9206f20f2ca1f142215740dec2bd229d06d6507819714b906c60d881b5013636f20daca39093a0af41de82608363282c24e9073217106965068197149905ee067805f231d04f65068291146904360088a4d146a15a41a590b881a3004452a8a7f1486062c1ba8a73046e19740d440678cfa019a063c01d037a027e09e80d1018e06d400e82a90b321a2439b809f0992043433b8fb70b3a3a3a086c689026a2fc204fc1ff003a166439b82a90d12027c25f8677028d031e06881b5018e065c068801d021a0aa42b1805b278e06947e5413d81a204f4042801d097e0aa40638599099e07940d88e4511a603142c1817a836316643448737036207ea0f2c01d0552031c040805b036a166426784bf0d12079439b81b18cee3eda09ec0d1010a007408680c70552158c2cc84cf097e04f40f5927f03e20ee42c181b083d7007415481eb03ff037c8e2413d803a0aa404081b503d5034600e826f027901362bb80a901721dcc7ed902504be10cc13584d9065a01340689096827b094c09e41fb97ce14b45f5417b82f607fc29381fb18d507fe63481fb844a41cc22b41f1832e158c7e58197104a06943b983b726422f7a09ec6890b3202140998737027a027c14593c2813f027c5f6413d8d12031c0cb813d1d1d019e033929e83cb079c5f88be90a7a0792033c87110ea1d3403341eb83d6031a099c10b238a137409941eb8d12065c740813d827a14ac0dd416f877205ba0f3c48917e20ef462241e58b061c6438d8c491da21b245ec41a5832e05be1ce8825248e20b209fc30d18dd031e00e81bd018d022632a808881c70af40d240c7803a0434055826f027e12fc0638af71596160c0718e45018a0ac2071c01d015609bc56586770b0611ac57f8ed108ea21d4062874d238a129c57d8431010a2bd2063c253003a09bc05580c7021a04fc071924b10be21ac7ec875102de007c0418ab081c70074055826f021a038c0b78b10827f00740608253027d077e0088a7e83b30ee414241cd8b0e11620d3c56720dd067e055851e81430f34050418b80222a42074c3ab01d104e609c81cc830312fc00b4015802a005a05ec3ab0179018624d806082cf158400b4143808e2f52051c2cd008d02861a6830e8007028c00180a0827f007413786890b321cdc086839f097e04fc040805b028619dc7b0814781d63eda0a1cad70316051a09fc01d021a09bc02d8085027d038e1c988790ea2038c02d8aea827f14340a18ed110f21d440b3852d15ea049c09f416795f2049c576414395a214b456641278726038a086c26f008d03d63988fb281c70edc9e8408f9f96135c093407da64a1a9a014c65517410076129808f00fa00740148081065e016c6288b9905222bba047c08f0232011c1cf858100fa007402d80e301ea0a449c68b7281eb2f7410d8b9481c72e7462a8be501360b82047c11900fa0074014832f00b62bcc086885f1fb213e203ec029010200740478119008e0cbc071807d0b0a0e7c07a8bb7271a2df207ac3bf0b0a0594023839f057a03d485c885f1fb206ec38e40f586c62ff203ec165178a326403e8c0881c72b0412b8ad2811f0464023808f1d6621c47ed83bf057a4d3c023839f00520cbc00e8fdb01c6059439c82ef046e14ac0428baa81c74d3c1498abc811f04642c08561003a00a419780e302ca14bc1488b8102a612dc23591f10cee217c3fa808f0e85038e1628ad681130cec8354081810a050a02dc49b00b5019e2c080e280b70d5c044401d803a00a403380f500b60b9c1e081bb0e3221c443a8843010a02045d784bf066a020c595401d8052016c07a801d00ce059c0c08be080b7050c264805a830319ac5be4167864e30240b38ad70286065c16740f5833e00a400e80f5043614ac0428b9281eb00a41938067003a011c1cf8181033e03d40b28561057a3acc4388fdb06b210ec38886ad0c9610bc295813d01062c940d2c33d063103d6283856101ea21c47ed87110e1e192c356842f052614ac55d419f80520c9c033801d008e0e7c0c0818b033e3acc295808517b5067e2b088711fb610ec38886ad0c9610bc32b852b16ed062e283856101ea21c47ed87110e1e192c356842f0a56) (ReplayFast.packedGroup 6 0x3f2a011ca1f0a622832001c015059a031c29380030d9613ec2a68545004603640b0804300cf01ac2b08011018e2a6c295806680d7158400880c70a56019c5208a7125860a4a033c43d260e1ab451e812903d5010e00880c70066019c264852b150d008e2a78011018e166439b84bf14fa010c0119029205614647cc843114f210740ad925880cf036415786cb0a9e151427d80a904ba0f0c0a780ef06fe02cc2128407206a1252001c01500061a242938165018e008c1e3802d14b219dc10d8a4707520ad41a383f314ee0d9482981f5250d00b625f8689073e158400880c7005a3b4410d88710a563f6c388864b00ce29041248a3c80cf0ea415a83470172485c22182750df208d47a1932d099229b2016c4bf0ac2031c52980c3078e004406383a9056a02e490b83f30dea00b40894023818e16645418737008604d2001c5070022031c50f8a13033219cc3be8757000603641694003878e287c33984730d12283416e821b07520ad41a380b9242e000c1f9855d0dde371a00ac39f0ac2031c00a8023009315841b88fca804705fc50f4015818e065c0248023002a21c2021c0c7002213242958a788067034c15784a88047065c00880c70992006e2958a14802b3f6c00880c70415004e008920906fe0dec46380c1016e160428380c70a4e004c13f818d240200f40774013818a08845208a5305562a6a008c011018e004c00d858300460abc0de8181002a04e42cf8075104a283c0488a60804700440118217018e060402385830026059c021859f10463f6476882408047011c0088013006604f43988e5c8023004403386cb0a8a37f42bf860f018e004c0c08167019a008c2cf80b1007201aa033c013018e011c03380c7008e004c1c981670b0606040f180428023031c009801b002201f452e8a0f14c229941cb894480fb031c03380c701aa01f42c1818106e2167a03ec011142e0bcc50d406794f60bcc0ef4043866e294201ac8231fb200d47688a8302de287a01ac82d0ea220941cf8a4d141a01f452c4013806a004c15780470086085c06382b502ce060415780c300ce2a5433e8157147d019e06382b5055e060400881670186160c033839f271a093a061ca3502462962033c0e51551010e01a8013055e011c019c2af056a031c01985930086294410d8a3e8087199c0c0865501e900ce15a82af018e00440198a511522019c54a4033818e060408a81ed05b9004e009860f006a004c15480510066031c0088599008601ae00880c303020044035852714fe2a7c8da8a4280d7290432c81c080870ab4154803909f60dac00781370392010c52e8a69146e46d4530404383ca010c89981af0e6e3aea021ca2f1466289c05d8a24802700cc02380130086031c00880c3018e04ec0c0801100d6089c1648a7e80d70e7c0638011033e45e40fd4043802600cc01a8e450a8e032c06782328027011c019803500d6031c00880130086030e1088a908087031c11c8393002203dc2ce9101049d004e06380a300220fa405a8dfd0566010c086854503ae03140098193221a0f34007406b808e00cc01a80c7272208e415c85990072034403580c301fe4f1c39b855b046e19741e480fd1b1a1fac083413b802203da086ca7f152e0dd42f18a2e80872a3c53d80430bc628aa07fca47147602ec51c40c3952a29ec05d8a6e80d7043452c4033818e004406180c7040a00d42cc80ff05520ab43078051042601ac0da8659035e00cc39b938e81ff011c07f80c7047503fe06381a5040a05640ff406b9412065c5134035806a01ac07f8139818e004409d860f0d9613ec09c8545041e003c3f88051221904ee0238217018e00442c1824f073e04ec52a938d031504ee1cf82110a4e4e3452940ff80d600d4063801100ea011c049817280eb031c0088599059a01d406984fb02e2036492f81f10cce071c10884cf0a4e021c520872b036101d606380110b060f1c2cc813d1c8a459406280cb019e01d407f822714aa286c0c58541148503fe1e383a924e60c7c1f940758afa165c3838471032a1f5407f8075087d01ae01a80c70276183c36580d309f6151409b81cf09e637f4028806b002205ce531852714c904ee01a80c70022073c0b98e4522ca033c09d82270463290c10d8a54844f149c529821b148104ee1f4819f01f204ec0fd42118a4e2a3a09dc13b07d20ec4121828d092d07ee2cb823082e7166439b80c700221a240b98a5505162a7a0b9c0c70b321cdc34481fb042205cc11e823909e60f7c1134211818e00441f48dfd0a8a075c06284f30a3507ee528828b1529075e2938a9b08ea294a0e7c0c70022030e10685990496149c0cb8a18806b030c01a81bd89f606f402f844a837b031c0de809301b207ea0dec6cb0a8a153427d80d3018e00442cc82cd02c203640b8925f038e133c23084fc82e3031c06c81f10cce0604365857f09f6034c1e283c306fe101c14c866d065603540ab81708363195426a8291141105c606a8a3f141619540b2822508d605c40eb885e81b3183c046c347041d00d606180c70c1e13ec0c08137006a4e44761803900d628dc53490cd14b901ae33385990e6e004436f81e4806b031c01a81b5011a014201ac0c70c1e1b2c0c082050a8a153427d82cd02c210f427e86bb0d6e103c01a81cf0caa07845094035859a13ec09b86cb0afe)) (q (ReplayFast.packedGroup 6 0xc5c69093177d005633384d480274b0c38740118cae00a2001c003005a065c06380130036004450d8163141a10e4001802d032e004406380131436005450791c9024e2842008c0130022031c01f801d006a011a00ec0110182006c00980c7005a00740b184e71485007600880c10026031c01c801d05a208c200ec0110af6030405b801b0b0a004c0638a53152e29042ca801c8073006c0638003005a0f5c84986b310be21947ec87911da2014200ec01d0811006e0098011018e000c01681970036287c54f803f118e0b448e48a6902062a6c53b8479034d00b60168039018e010c009816300362a7c2b1808d07b6290a01cc04b005b013402180130092031c1d280390462472440480c5005a28d452584bf00cd00b6063804d0086004c01c8231005a0544008880900923b444388fdb23e2192c12a8055008e424c1e080c50b2a086c52084bf014e119201cc04d0086004c02480c7008e00441d2816501720ea415a834700722954525912d101212fc1df82bd10e2031499487c48073013490b82b5078e0ea41f983650dea0d1c00880b90092031c021804701460e940b283c11da221c47ed91f12126192c5168275263a08d494b873907ea00e2026c0c70006010c0b58047002608348e48a6b057a29340248585014600441d28165003617241b1887104263f6c21d90930d5a29f434484d70aee137c03940498036031c0098a9f239229dc54183c714b21a2410d8677148e0ea415a83f306ca414c28792868087031c0218049009a058c0098a1a80d30dfc1e140678cae01fa026c0a30ac2006c50681bf143e011c008801314363b4401688711fb6424c3878a190d5a15dc25740498086031c509404380860124025c0c702c6004c53f4049808601240088047018e004c0258a4c80930044060801b04562fc201bc657046e02fc438402f80d201b48c7401d818a0aaa00ac0150145000e092801b003a00bc04681630006004c026402f80ce00740098049136600dc01785630006303425f8534809300bc2b180030091019e0638003003629a2024c17f183900d60b18a64805f0124001801d003600d456c86cb005e154427d83e5041d00d602480030ac2006c0bf8ae48007000c2b1801100ea15dc167808f0022031c00e801b006a01f4048852b098a0c040f785dd1486192c03381da8123031c0098a8880fb006c9e440758006409c063801b153616142b18011003a12fc08d817f03de290453e864b00cd01ce21e84b080cf02e42d04003818e012400e801b0006058c50d40498ac2019c0bf804880cf004c02180c7003a058c53f4049818e007400d801302c62a7a00ec01d0026031c52a8067009228342b1801b14b219cc25f899d04c5019e023801d018e29341c9801b03350076299801c809729fc76882d110e2127c53e4049a44e03a200ec01b003a00440638a1f0036011c8138a9b0aee15840018a9f0b0607442638825012a2a3200ec0470036012400e8011000608841c38a9e8093011c00d801100ce2a6c2939093153e21ac0748751150609dc0608a46805f046c55a401b8c1e011c01780490e0e165c00d8e45009600443658013034a083436c819d23920a5c03a8073032e28449be8a1880e701cc53540758c8e11b48fb918280e70af450982cd020a29f4097858d0d6640bc713830b1c1901ae32a81e08037183c035804b0022004c0399027003615dc2b0817d011e2952039c56100d6012c0178177141901ae017804b0092284c2cb8011002629fc36c819d204e29f42d984c709ae0554171404b8092027a017c0c7002202dc46380c10b2e1b2c8b280131c8a087c07c804b04621b640ce802f04aa4a5c117401da0ca0072033c0c1003901460098011034a295446391c9020617f452540498c1e0122026c05102362e2a024c669003a012400982a114a9012600e801304360a845214043a1d6004201cc2bd14e100d62c08585153d00b61e38dd2804741e422880690319004e00880c70026011c0698015004643ac0608a5d1c8a28dc2738a688047031c0098047002a008c52e860f14d219cc06c8223146d008e0638013008e005450781970ac6004408d8fcb146e2094011852714c5008e154804c802b00441b780508027004406380030b2e004c060826d0d96089a009c0030c1e004c00a85270006031c53e8a53043619a4520401580064594008857700260f542cb8707059a141c06380150faa063c23692570e62293410d852b147629e405c82de802b000c8b28e450196004c063814f25de14ac0398a788027000c3078527002a004a00dc17d14a500560cb80488027000c1ea85970e0e0e7c2b085810a0e00440638a0d143212fc33b85771fba192c7229165018a004c50887d5024e11a42764013829e095400d40038022031c00190eb0182149c0098a7d1476086c00a8a4c8027000c00885270182031c00980151536139c52040158a0e000c00888c709f600e490040138026000e16680c7002a000c293802301a600b401a86cb01b2010c8c7854d0a8a058403340358a4e0e7c2b082cd0b0200440638a8314fa19cc25f811b1f9615dc82d899d147620943258a6b01720aa43b98fdb048e09cc967870f263a040c356832d0a0500b650980d90236282a011c0030ac2031c0118165006a1a2429380c7023600b452c8a470cee0ad472b4035806a) (ReplayFast.packedGroup 6 0x12c1e6816b006e045407b91c3005900de2b7816525de0d1c0288047078200dc76841099c8a031401380a7027a0ef417f8669008d02f6015806b0212162c05e8c5f0caa15e205ec10b017a2d64041801682170b24015410998ce0b2464140f381060294317805d0bf600ac07982c916d103ce2fd802b1dc24c5443c875105922d14093810b16762d940fe852916c50176770806b00563a5c33b81e716ae2d042fd8b4f035a042402e8b52814b3b84035802b1d2e02940f38c670b1617ec62f84b90caa3d62052c02b014a17ec77082c9017b320c623833f2709029601585fb05922d62035c06b062a01ac913801680d73a5c2c880a50e6642bc0bc925709fe18742de828f029a38fc035858d0c7a005c1b38704814b182c74b86892456031401587350c3213fc90b80bd014a03cc0a98bab0a522ed20a9c6750b120be2079c6750cce19547e040a58cce029433b80df1ea902f63338689037610047e0406b8e5e3a22015c0f10306094c74b802b017a03cc2fd8ad7180202140358bf8817b094c74b802b030605a42948c08805717ec0158e97017a2ff491391c501e62fa40a98ace817b3a5c7708bdd030614a45f984cd222a16b456783a501061cd459882e917d100ae0c180191dc23a5c2b28189097219cc2c5846b032a2f8426980bd09122f647f091b510e22dcc39d802b02ca2b2205ecee1004e2b241d280bc832b489c8e28489018a11920c4c2531d2e1a241df884903120b2c91541898ce612e41df81831d2e06245f682cb23890626235858b0aca06b41888be7099a35d20c1c2531dc23a5c2fd81830ae20204197861908f607f400f8bd917d22fc43398be7035a2fb20c1c5fb04a63b8474b8c0717be2fec1df856b0caa44b40848871018a3f6c915936917d501ae260841100d5054e98a88750e9a19cc0628e9702a62ff40e68bf3010a005a085c017238a032c042810b09ba01c20a9d1c91d2e2f7400b808102622fec2fc8bce81e317ec00b40bf9416060c9138ab9017e3b8455b811706760e4c0788ac5077e0f747e6815283072b0405f8ee1022e03c40e288711fb6424c55f861903062ae208bc1171572054c4388fdb0307492c55e85fb017d054e07893151589045e55a80bf0e6a0532078c117017e03c491580c5215e19b42f683430c320f4c5608ab5157e2af41cf86b320b2161c1aa4117957602fc078873307aa282c8e19223158214a455f40f19572282c05f859107aa064c06291c315821cbc86483450b5a15cc33684b3157a11ac2c384ad249a1fda05ed105096642c204ac3a30e223fec2b38094811f009c047406f855e0adc06882b5001a05bc32b802700fa02f41e38ffb10be219c7ec884301e2045c033818b225a3f8480c869902b60dcc361825d1dbe01bc0fc8207015e3dc208bc343001903c61a18688817b0d7400640af8b764bda052c65702a5009e0049227017a005a004c027001202948c780f1019e077408b40a580120294057804f022f43ac00b4009878e0eac0c181890a8a4b940c880cb0012045c0074027878e0eac0ca8183031215149728191007a009a0cac3ab015e029413c8208831f05fc3338f4482bb02e4189885d0345000e001815c8063000c018418b80064d120c0c00309690036001800c802f000c00b417f8006499a0bec003268105de00192a882e7000c96e4171800629120b7c00316fd059e0018a5682b7000c5f1415980062bc20aac003182905460018c52827b000c626413b8006310a09cc00318b904d60018c9e825f000c5e1412980062c62092c00318ed048e0018a808237000c636411580063192089c003171904360018c2e820f000c5334105800630ea081c003153903fe0018a7481fb000c55040f98006287207bc003151503d60018b9a81d3000c5dc40e380062e9a06cc003146103560018b3e81a3000c59a40cd80062cb2063c0031695030e0018b54817f000c56140bb80062bf2058c0031639029e0018b068147000c587409f80062b8a04ac003162902460018b6e811f000c557408980062d9a03fc00316bd01f60018ad480eb000c5f74073800631ea036c0031935019e0018c0a80b3000c5e340518006323a026c0031901012e0018c268093000c5fb404780062ec201ac5f50f25004e001802d15fa016c62180130c1e09bc3658c7b174e15fc33983bf10521c72009c003005a016c6218afd0ade307c1ce825300062fbc63b8c7b0e6e19d400980e30d5a2d5491b868918ca206c01a402d84a600b2021c00317361b245e1403980062f0c5bf929f178d00b600f87370006003408c802980064d149a3401f803e1cbc2e985ac803f00a4016801f007230e200fc3970bf63a5c0dd80430b16020c00f404397a60164616401f87761c7443c8751003e2ccc9c68b64806b10c47d1402d805200b401a803981063a5c02d93c70bf60e5c2b78039180202245f2403980b617ec2c882c918aa2da433b937d024e32543e68571225e210c23d84b3066a320a01ace970bf62f5c1648c30805b00a401683bb1fc20eec43888791fb61d44925801f017617ec02d8083168900b61cb85fb00b64c544388fdb249630440e58083167500a674b85fb00522b4c1648b0c805317ec02d8e9700522c441648ad6805316240148393005a492c9c6885f25822b22016c0bb15d500a656e838b158d007609081aa8037))) (q (q (ReplayFast.packedGroup 6 0xd601983a50006162c768938d10e221d47ed87a923e2192c04381730d12062c00183c703ea00ec01a80f5006e054201dc0cd011200de00880b903461324024840a806b0f1c0ea8ef9050a0a1c0088377018a20240c68043026e453a019c003004e02c403e81591da221d43d48033017e00441d48fd501f100ce3d68087011d00be0ad912d00cd00a61a180288057195c33b828722121e1a014ce45018a183c0aa81f70285008e7fd885f1fb2008c030834900de3b4407e4023801a3fec43387a110be3f640018657078e0e941a983c300460df47f08ed10ce640641b986c3066205240a780290286057c209810c8053136c04380d8804700341e1837f0006195c12683c7020a008c03380870ce2101c395809103e641d426a4023823e021c04840118022003400582b305520ad40118e4522ca165c06281370246059c06c83990536035c07f402582464e1407e402380220ad40058023001a0acc154812302ce03e407e83991da242b443881771fb6428c14140238022003400592c5016a0fa408880fb036e0b52008c00b01e1003e32a858e801702140084007807e005a001c009002200dc0128005097a034c00684fb0d96153c2a2808d078e001c26780a9000609740a780ef0166010424a8417015e1a0c034840680070094002816309f600dc0068011001e000c336840700ca0dfc8ba83650115000e0048025000a12f4365857f02c6023401380030c561a7441f88411fb23f6c00580b1203a0162005c71d0e2e0efc0218ffb02b1001e013800d09f60584365854f0a8a058c046817b031e00cc709800f011649041b280071e320b5c0834003804a001427d8009006e00341e381630046004401381610d96153c2a2808d005e002c7a3818f006603240018f488017003406983c702c6009c27d81610d96153c2a2808d099e039c054800b092a105c05786830051002e0738027005600348ef80410bce03bc00580c90051002e00580350dc200ec70c400b801606cc01dc04300b100d60b680031b7500be0068f3b1ca2384479a9029099e40cc0738db9092a05b42f387db017d001601283c7006e0034004818b0d1200140178f3b1e9e008c404845501c23d1a017c68903160034014c44d1e9d00160148689031600941e38037001a004437986f907e60ea40178f3b000a37847558f5d1e3e0b64083402f805e1e2a002c0290c6a00240c58037001a1be43448f1f043a00d477c80051d5500a6344818b006e00347b04025806e003439b80290e6e00dc00683d101a600ec814902b009608fc14c85130022002401281a3099e12f47a5404b806e00ec008902920661cdc00686df02e100ee01b8011001a1cdc01d8f60806f004401b803b8ce603f201bc009006e0f1c01382a7009201bc01d84bd0cae055c80e853922ba02c2024c3a705b500ee25e806f056a033402c833510da3b4201bc009006e1a2400f8737097a051a01bc73700220024024804b01a60a741e891cf053e1b2c27d81630a8a0194246914d004a00dc0f48219073500de045812b007600da025c0490e6e002415686cb09f6058c2a2845101ca015c0c28036809340ac81480d307a2015402482a9047e3fdc3938513241a145a024c4fb0d9614642a7854520521cdc00880092066017c0248e310116010401d8495099e12f44c1404982c640ac81480d307a21cdc156804900960a646f182190795012e134861d06be1c0a024c21d07b1011e33980b0806f3a3c7d18e251b9205b4015c4310251007e39b8f608023094c008401987aa467400682a2802304cc00c83c706ce004415383a7202a0bdc15a814101ca037c02b8071032615642a782f48023004400c805b06ce00347ea839106fe0ea4041800d078e1cac28b818b0d1207d400f81731e3e3aac69c8ef90402035409080cc800b080437980051eba1d7c7af401f82de03441b681428033004400c8737023203ac014401980221cdc00481191036062c3448fb708923e8a008c01101d6037c88b838510b2050487b854901ca025c0384011802217ec00c8077084e3a5c770808324b6002401582530d1200dc00f881b1c1247142458320806f19dc796401f889e111479a8ef31e7603841408de880330cbc04081fd003d0046129803700d600ac74b85910bf600640a590c1010619dc15c866700223d5200cc5fb006e0064035802b1d2e002433b868901e641e433380111f763e742228b011f1100de2fd8253001203cc035802b0cee3f5c7708e97008e20fc4208fd91fb604fc01b934f044a04c456c4047801212f40158677066a020c02e4037827e130432a869710823f6c112806315f5002600480f1001217ec77080370ba6020c0524037801216b439780bd00130024024811901ed0026004813d077a00dc0538027022a013402382370cae06a4025810101ed013601b80a7015603da01bc009006e04240288ed110e23f6c7fd804707520ad47ea80f6806f0e940b28009027a0ef408a8037008e08dc0d58ffb10be1e94389850500a20c1c2cb9299243100de08a8009027a00dc19f80f7010601fa01bc115001204f401b83d50b2e0e941de83dd0f9203dc0418191032601fc09b80c5015900de08a83a50e6e014433a8051077a09ec3448ed11ec221e41598751042a01fa004c00900c203da004c037014e47240048115059203dc193804c806f) (ReplayFast.packedGroup 5 0x340008011001e048c0b3810723920ee411b81a901fd0036008800d001e0004469801480230064000800f0022004c1d1816701f2041c09183b902ca0072008c011002e231c01e821e80330044000800500320c9c0b8401981c600b40b84017801a003c00080158316007a002c0050023002c00b4005800a00040058122800b004405c801901c2003c00880b9001600540b386770ade006406580c50732000400d8009000a0c0c25e8f351fba10c432581030386057200dc16700f6021c06c801b22ca007e344801e803704dc077829b01fd00660768e450992000a00ac0c1001603e2007c015001e183c001801900b24c544388fdb249603a40b880a909f601ec02740198c1e005400083d101a60044216826f047e40a481586710452188432f801903721c9c01281070682036200cc0190172005a00cc01109ea09ca00ac001001e038c1378122801f00043078003001e0214091400f8d96153c30780030cae0e8c069800f002a02c400c871110d61d4400d91c7020205f401883dc8037183c07e40198ace15ac09a806d016e08b200ac60f00021cdc1dd865707464c54339938710e2068434c83391fb618ac9c090d4801f3fec42f8fd9262a183c001808501f9000600c801b001e008c00c800f060a006c32b824d0006009c1e380b1008e0004037807d009213ec04f814f010e057c047872b0029000632b83a3088208dc1e08ed1034221c443a80870d3241243d4808f0f0e0a1426d8000801f0064017801b0032000c013816309f6003c058812902b205d405180f90282057a007c0190126034c0b1801b00063fec007885f020a44ec0aa400f8cae0e8c1268ffb10be219c7ec87a1001e0084896806d0992021c944892d0121008609c8fe1010e0dcc26d80c6801f15bc04d800e8037006401383c7003601bc0248021005e0234365816309f6016407a80bf025e044c2bf81370ce6010c15e8165074a1edc81d823503a619c2010c34702de126c0b8401b8032000c01383c704f600bc8e48347007202fc2b7802910e20e940bf8fdb09921c3c356835304fa006c1d382a70582422c050931105f649ac09680450b7a0082014c0390f6a02fa00cc7310686003490b8903003205c43078027006601f40148343006a1cc471f40358cae01bc0688731028900ce72280c5068619dc013853b097a002401983bd02b2055408f8087018d00ce32b83a3046e0bfc22d809f0f4e3f6c9ae810e805f0f1c0c5803302ca0e9401a86571ff6217c7ec802f1da205cc11b8139223a3a9404882a7020900d601a806f02de0ea47ea8166806b1a240c583c7006a016400883a907e60d940fa81811df1)) (q (ReplayFast.packedGroup 3 0xef43d287a1108604ec01580ef00f2030a003c01100260ee400380091ff6217c7ec800b02064a7c04e80fc801300140058170800f00140068013002e006432b8399000e056400480b10e26217c07c820301290026003801b0146001400680130772006432b83991c8a031433b845b0a761e9c25984bd20923f6c0048259012a0264029401b8592004a003c007001900661668117000f04040034017801a0184003c00701f1004e007800b02cd00460088657001a04c407d8399001e03e40b381650ade3fec1dc823720d6217c28287a5239203fc389830701fa061c0ec4011801a04c40028170801b001400681710cae) (q (ReplayFast.packedGroup 2 0x391400a8003010e0ae2003c001001e001c03a8677000a038c062800d024a00242c382f900e50036000800f000e01d400280e3001a03ec8e480bb03ee04ea004d165019e032c0038001001a001400480bb007e0ebc08d811d0972036c06e818e8013032c0628001001e001c03a800501c63fec17f885f10ce) (ReplayFast.packedGroup 0 0xb01e20004002800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30790 : (runProg 6 (evenMask 217) (s30790,get4 s30790 0) p30790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,Z4691,Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5558,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7206,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u68 Z183 68),(R Z4052 u12 12),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1167,(R Z5007 u12 12),Z1167,Z1167⟩,⟨Z1948,Z5756,Z1948,Z1948⟩,⟨Z2831,(R Z7464 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z455 u77 77),Z4187,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1358,Z5148,Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R Z6356 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7587 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z715,Z4451,Z715,Z715⟩,⟨(R u93 Z1488 93),Z5430,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6660,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3472,Z7742,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1027 68),(R Z4937 u12 12),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1753,Z5607,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4082 u12 12),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1199,(R Z5050 u12 12),Z1199,Z1199⟩,⟨(R u39 Z1987 39),Z6036,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2907 49),(R Z7502 u24 24),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z501,Z4286,Z501,Z501⟩,⟨Z1392,Z5315,Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6420,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,(R Z7640 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4512,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5455,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,(R (R Z6934 u24 24) u80 80),Z2469,Z2469⟩,⟨Z3531,(R Z7790 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1076 93),(R Z4959 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R Z4119 u12 12),Z293,Z293⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),Z6148,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2997 u126 126),Z7525,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u79 Z539 79),Z4332,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1424,Z5352,Z1424,Z1424⟩,⟨(R u45 Z2305 45),(R Z6488 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3323,(R (R Z7659 u24 24) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z923,Z4552,Z923,Z923⟩,⟨(R u29 Z1568 29),Z5493,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R Z6991 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,(R Z7845 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,(R Z4982 u12 12),Z1128,Z1128⟩,⟨(R u68 Z1857 68),Z5710,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7435 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4150,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨(R u124 Z3035 124),Z7553,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u68 Z605 68),Z4402,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u124 Z1455 124),Z5381,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6568 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3385,(R (R Z7684 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z958,Z4599,Z958,Z958⟩,⟨(R (R Z1630 u24 24) u64 64),Z5526,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z7091,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1010 u4 4) u24 24),(R Z4905 u12 12),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7211,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u68 Z187 68),(R Z4064 u12 12),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1172 u24 24),(R Z5015 u12 12),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z5773,Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7481 u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4258,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1368,Z5156,Z1368,Z1368⟩,⟨(R u44 Z2191 44),Z6368,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7608,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4468,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6676,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3495,Z7759,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1031 68),(R Z4942 u12 12),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1761,Z5616,Z1761,Z1761⟩,⟨Z2626,(R Z7291 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z277 72),(R Z4087 u12 12),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1230 72),Z5078,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z1999 39),Z6072,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2934 113),(R Z7507 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4292,Z505,Z505⟩,⟨Z1400,Z5320,Z1400,Z1400⟩,⟨(R u44 Z2244 44),Z6444,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,(R Z7644 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5463,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6944 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3540,Z7804,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),(R Z4966 u12 12),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1823 44),Z5665,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2731,(R (R Z7411 u24 24) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4130,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2069 72),Z6180,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3018,Z7533,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),Z4346,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1440,Z5357,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R Z7665 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z930,Z4564,Z930,Z930⟩,⟨(R u93 Z1583 93),Z5509,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R Z7033 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z4990 u12 12),Z1137,Z1137⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨(R Z2785 u126 126),(R Z7445 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z395 72),Z4155,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1344,Z5128,Z1344,Z1344⟩,⟨(R u44 Z2147 44),Z6276,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z3080 124),Z7562,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4420,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1459 124),Z5389,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2336 45),Z6588,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3420,(R Z7696 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z967,Z4604,Z967,Z967⟩,⟨Z1639,Z5533,Z1639,Z1639⟩,⟨(R u49 Z2530 49),(R Z7109 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1018 68),(R Z4909 u12 12),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1723,Z5589,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z7229 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4068 u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5023 u12 12),Z1181,Z1181⟩,⟨Z1973,Z5796,Z1973,Z1973⟩,⟨(R u56 Z2843 56),(R Z7486 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z491,Z4266,Z491,Z491⟩,⟨Z1375,Z5164,Z1375,Z1375⟩,⟨(R u44 Z2198 44),Z6388,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7629 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4478,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6692,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3501,(R Z7767 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1035 68),(R Z4947 u12 12),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u39 Z1770 39),Z5624,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2652 u60 60),Z7311,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4096 u12 12),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1238,Z5087,Z1238,Z1238⟩,⟨(R u39 Z2003 39),Z6092,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u62 Z2964 62),(R (R Z7511 u24 24) u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z509,Z4311,Z509,Z509⟩,⟨Z1409,Z5331,Z1409,Z1409⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R Z6460 u24 24),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R u124 Z3297 124),(R Z7650 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z897,Z4527,Z897,Z897⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6953,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z7810,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,(R Z4970 u12 12),Z1105,Z1105⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨(R u62 Z2743 62),(R (R Z7425 u24 24) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u72 Z332 72),Z4138,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1311,Z5108,Z1311,Z1311⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R Z3024 u60 60),Z7537,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4351,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1445,Z5366,Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z7675 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z934,Z4572,Z934,Z934⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5514,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2517 113),(R Z7080 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3882,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1143,(R Z4995 u12 12),Z1143,Z1143⟩,⟨(R Z1920 u103 103),Z5732,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2792 56),(R Z7451 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5133,Z1349,Z1349⟩,⟨Z2156,(R (R Z6301 u24 24) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3087 124),(R Z7568 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z686,Z4426,Z686,Z686⟩,⟨(R u29 Z1471 29),Z5418,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z6608,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,Z7723,Z3451,Z3451⟩⟩,⟨⟨Z979,Z4651,Z979,Z979⟩,⟨Z1650,Z5541,Z1650,Z1650⟩,⟨(R u113 Z2550 113),(R Z7136 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1023 68),(R Z4914 u12 12),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1736,Z5599,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z7236 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R Z4075 u12 12),Z247,Z247⟩,⟨Z1195,(R Z5037 u12 12),Z1195,Z1195⟩,⟨(R u39 Z1981 39),Z5806,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7493,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z497,Z4276,Z497,Z497⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨Z2233,(R Z6401 u24 24),Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7635 u24 24),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u15 15),Z4494,(R (R (R Z798 u8 8) u12 12) u15 15),(R (R (R Z798 u8 8) u12 12) u15 15)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5448,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,⟨Z3510,(R Z7775 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),(R Z4954 u12 12),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1813 u103 103),Z5642,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2669 124),(R (R Z7342 u24 24) u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4102 u12 12),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1249 u120 120),Z5091,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6128,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2976 124),Z7518,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4318,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z6477 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R Z7655 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z907,Z4535,Z907,Z907⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6973 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3582,(R Z7816 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),(R Z4978 u12 12),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5688,Z1850,Z1850⟩,⟨(R u56 Z2750 56),(R (R Z7431 u24 24) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4144,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1322,Z5116,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6220,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3031 124),Z7542,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z562,Z4379,Z562,Z562⟩,⟨Z1450,Z5373,Z1450,Z1450⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6548,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3375,(R Z7680 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z944,Z4594,Z944,Z944⟩,⟨Z1612,Z5521,Z1612,Z1612⟩,⟨Z2522,Z7085,Z2522,Z2522⟩,Z3635⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3886,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1147,(R Z5002 u12 12),Z1147,Z1147⟩,⟨Z1940,Z5742,Z1940,Z1940⟩,⟨(R u39 Z2801 39),(R Z7459 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5141,Z1354,Z1354⟩,⟨Z2182,(R Z6336 u80 80),Z2182,Z2182⟩,⟨(R u124 Z3096 124),(R Z7574 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z694,Z4442,Z694,Z694⟩,⟨(R (R u29 Z1483 29) u61 61),Z5422,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),Z6620,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R Z7731 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨(R Z1656 u80 80),Z5550,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2554 113),(R Z7197 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,Z4706,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5566,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z7207,Z2575,Z2575⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4058 u12 12),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R Z1169 u24 24),(R Z5011 u12 12),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1949,Z5760,Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7466 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1359,Z5150,Z1359,Z1359⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7596 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4452,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6664,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3489,Z7743,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1028,(R Z4939 u12 12),Z1028,Z1028⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z7287,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4083 u12 12),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1200,Z5073,Z1200,Z1200⟩,⟨(R u39 Z1990 39),(R Z6056 u24 24),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2921 113),(R Z7503 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4288,Z502,Z502⟩,⟨Z1394,Z5316,Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z6428,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3246,(R Z7641 u24 24),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4513,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5457,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2475,(R Z6936 u80 80),Z2475,Z2475⟩,⟨Z3533,(R Z7793 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z4960 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7402 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,(R Z4120 u12 12),Z298,Z298⟩,⟨(R u93 Z1286 93),Z5097,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),Z6152,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨(R (R Z1437 u12 12) u60 60),Z5353,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6492 u24 24) u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3324,(R Z7661 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z926,Z4555,Z926,Z926⟩,⟨(R u93 Z1580 93),Z5494,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z7029,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R Z7847 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1133,(R Z4984 u12 12),Z1133,Z1133⟩,⟨(R u68 Z1860 68),Z5711,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7442 u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z389 72),Z4151,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨(R u44 Z2138 44),(R Z6248 u24 24),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3038,Z7558,Z3038,Z3038⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4403,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1456,Z5383,Z1456,Z1456⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3386,(R (R Z7686 u24 24) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z959,Z4600,Z959,Z959⟩,⟨(R (R Z1631 u24 24) u64 64),Z5527,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z7092,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1011 u24 24),(R Z4906 u12 12),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7215 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u68 Z191 68),(R Z4065 u12 12),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R Z1173 u24 24),(R Z5016 u12 12),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,Z5774,Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7482 u64 64) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z486,Z4260,Z486,Z486⟩,⟨Z1369,Z5158,Z1369,Z1369⟩,⟨(R u44 Z2192 44),Z6369,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7623,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z722 u77 77),Z4470,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1495 93),Z5437,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6680,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3496,Z7761,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1032 68),(R Z4943 u12 12),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1762,Z5618,Z1762,Z1762⟩,⟨Z2628,(R Z7298 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z281,(R Z4088 u12 12),Z281,Z281⟩,⟨Z1232,Z5079,Z1232,Z1232⟩,⟨(R u39 Z2000 39),Z6080,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2939 113),(R Z7508 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z506,Z4294,Z506,Z506⟩,⟨Z1406,Z5321,Z1406,Z1406⟩,⟨(R u44 Z2247 44),(R Z6448 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3261,(R Z7646 u24 24),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5464,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),Z6946,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3543,(R Z7807 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z4967 u12 12),Z1091,Z1091⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨Z2734,(R Z7413 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4134,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1304,Z5104,Z1304,Z1304⟩,⟨(R u72 Z2071 72),(R Z6188 u24 24),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3020 u60 60),Z7534,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u79 Z545 79),Z4347,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1441,Z5358,Z1441,Z1441⟩,⟨(R u109 Z2316 109),Z6516,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R (R Z7666 u24 24) u64 64),Z3333,Z3333⟩⟩,⟨⟨Z931,Z4565,Z931,Z931⟩,⟨(R u93 Z1590 93),Z5510,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7039,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R Z4991 u12 12),Z1139,Z1139⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5719,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7447 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4162,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1345,Z5129,Z1345,Z1345⟩,⟨(R u44 Z2150 44),Z6284,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3082 124),(R Z7563 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1460,Z5397,Z1460,Z1460⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6592,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3422,(R Z7704 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z968,Z4618,Z968,Z968⟩,⟨Z1641,Z5535,Z1641,Z1641⟩,⟨(R u49 Z2531 49),(R Z7116 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4910 u12 12),Z1019,Z1019⟩,⟨Z1733,Z5591,Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R Z7230 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4070 u12 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,(R Z5024 u12 12),Z1184,Z1184⟩,⟨Z1974,Z5797,Z1974,Z1974⟩,⟨(R u56 Z2846 56),(R (R Z7488 u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z492,Z4270,Z492,Z492⟩,⟨Z1377,Z5172,Z1377,Z1377⟩,⟨(R u44 Z2199 44),Z6392,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7631 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4486,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1501 29),Z5444,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R Z6697 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3503,Z7770,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R Z4951 u12 12),Z1037,Z1037⟩,⟨Z1789,Z5632,Z1789,Z1789⟩,⟨(R u124 Z2662 124),Z7312,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4098 u12 12),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1239 72),Z5088,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2030,(R Z6100 u64 64),Z2030,Z2030⟩,⟨(R u62 Z2965 62),Z7513,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z510,Z4312,Z510,Z510⟩,⟨Z1410,Z5334,Z1410,Z1410⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z6464 u24 24),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3300,(R (R Z7651 u24 24) u64 64),Z3300,Z3300⟩⟩,⟨⟨Z900,Z4528,Z900,Z900⟩,⟨(R Z1552 u126 126),Z5472,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2492 49),Z6955,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3572,(R Z7811 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3855,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z4972 u12 12),Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z5675,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7428 u24 24) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4140,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1315,Z5109,Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z6204,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),(R Z7538 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1446 124),Z5367,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R Z6532 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,(R (R Z7677 u24 24) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5515,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z7082,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3883,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1144,(R Z4996 u12 12),Z1144,Z1144⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7452 u64 64) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5137,Z1350,Z1350⟩,⟨Z2161,(R (R Z6304 u24 24) u80 80),Z2161,Z2161⟩,⟨(R u124 Z3089 124),(R Z7569 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z688,Z4429,Z688,Z688⟩,⟨(R u29 Z1474 29),Z5419,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6612,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7725,Z3452,Z3452⟩⟩,⟨⟨Z980,Z4652,Z980,Z980⟩,⟨(R Z1653 u80 80),Z5542,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R Z4915 u12 12),Z1024,Z1024⟩,⟨Z1737,Z5601,Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,(R Z4078 u12 12),Z267,Z267⟩,⟨Z1196,(R Z5041 u12 12),Z1196,Z1196⟩,⟨(R u39 Z1983 39),Z5810,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7497,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z498,Z4277,Z498,Z498⟩,⟨Z1383,Z5182,Z1383,Z1383⟩,⟨Z2235,(R Z6404 u24 24),Z2235,Z2235⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7637 u24 24),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u15 15),Z4495,(R (R (R Z799 u8 8) u12 12) u15 15),(R (R (R Z799 u8 8) u12 12) u15 15)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2442 44),(R Z6712 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3512,(R Z7786 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u29 Z1051 29),(R Z4955 u12 12),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1814 u103 103),Z5646,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2674 124),(R Z7361 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z290,(R Z4103 u12 12),Z290,Z290⟩,⟨Z1254,Z5092,Z1254,Z1254⟩,⟨(R u39 Z2035 39),Z6132,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2986 124),(R Z7521 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4322,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1414,Z5343,Z1414,Z1414⟩,⟨(R u45 Z2299 45),(R Z6480 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z7656 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z908,Z4536,Z908,Z908⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R Z6980 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3585,Z7833,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,(R Z4979 u12 12),Z1120,Z1120⟩,⟨(R u68 Z1851 68),Z5692,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 Z2751 62),(R (R Z7432 u24 24) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z382 72),Z4146,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1323,Z5117,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3032 124),Z7543,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u68 Z593 68),Z4384,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1451,Z5375,Z1451,Z1451⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,⟨Z3376,(R (R Z7681 u24 24) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z945,Z4595,Z945,Z945⟩,⟨(R Z1627 u24 24),Z5522,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2523 49),Z7086,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),(R Z3899 u12 12),(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1148,(R Z5003 u12 12),Z1148,Z1148⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨(R u39 Z2804 39),(R (R Z7460 u64 64) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4171,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R Z6344 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7575 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z695,Z4446,Z695,Z695⟩,⟨(R u93 Z1484 93),Z5424,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6624,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3469,Z7733,Z3469,Z3469⟩⟩,⟨⟨Z986,Z4671,Z986,Z986⟩,⟨(R Z1657 u80 80),Z5552,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7200 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,Z4707,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z7209,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),(R Z4062 u12 12),(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R Z1170 u24 24),(R Z5012 u12 12),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,Z5768,Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R Z7477 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z478,Z4254,Z478,Z478⟩,⟨Z1360,Z5151,Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z6364,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7604 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4466,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5433,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6668,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3491,(R Z7747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1029 68),(R Z4940 u12 12),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z7289 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4084 u12 12),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1228,Z5074,Z1228,Z1228⟩,⟨(R u39 Z1996 39),Z6060,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R Z7504 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z6432,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3254,(R (R Z7642 u24 24) u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5458,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2482 u108 108),(R Z6938 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3536,(R Z7795 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z4961 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5662,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2719 113),(R Z7403 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z6156,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3012,(R Z7530 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨(R (R Z1438 u12 12) u60 60),Z5354,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R Z7662 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z7030 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,(R Z7850 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R Z4985 u12 12),Z1134,Z1134⟩,⟨(R u68 Z1863 68),Z5712,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2783 u120 120),(R (R Z7443 u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4152,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1336,Z5126,Z1336,Z1336⟩,⟨(R u44 Z2139 44),Z6252,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3051,Z7559,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4418,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1457 124),Z5384,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R (R Z7687 u24 24) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z960,Z4602,Z960,Z960⟩,⟨(R (R Z1632 u24 24) u64 64),Z5531,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z7093,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1014 u4 4) u24 24),(R Z4907 u12 12),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z7224,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4066 u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,(R Z5020 u12 12),Z1178,Z1178⟩,⟨Z1971,Z5778,Z1971,Z1971⟩,⟨(R Z2839 u103 103),(R Z7484 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z488,Z4262,Z488,Z488⟩,⟨Z1370,Z5159,Z1370,Z1370⟩,⟨(R u44 Z2193 44),Z6372,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7625,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4471,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R Z6685 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R Z7762 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1033,(R Z4945 u12 12),Z1033,Z1033⟩,⟨Z1763,Z5619,Z1763,Z1763⟩,⟨(R u56 Z2635 56),(R Z7305 u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z282,(R Z4094 u12 12),Z282,Z282⟩,⟨(R u72 Z1233 72),Z5082,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u39 Z2001 39),Z6084,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2946,(R Z7509 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z507,Z4296,Z507,Z507⟩,⟨Z1407,Z5322,Z1407,Z1407⟩,⟨(R u44 Z2253 44),(R Z6452 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3263,(R Z7648 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z883,Z4519,Z883,Z883⟩,⟨(R u93 Z1531 93),Z5466,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6950,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3563,Z7808,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z4968 u12 12),Z1095,Z1095⟩,⟨(R u44 Z1826 44),Z5667,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7415 u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u72 Z329 72),Z4135,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z6192,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3022 u60 60),Z7535,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z548,Z4349,Z548,Z548⟩,⟨Z1442,Z5363,Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,(R Z7673 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z932,Z4567,Z932,Z932⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5511,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2515 113),Z7054,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z4992 u12 12),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7448 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4163,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨(R u44 Z2151 44),Z6288,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3083 124),(R Z7565 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z682,Z4424,Z682,Z682⟩,⟨(R u29 Z1468 29),Z5398,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6596,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,Z7708,Z3427,Z3427⟩⟩,⟨⟨Z969,Z4619,Z969,Z969⟩,⟨Z1645,Z5536,Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z7117 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1021 68),(R Z4911 u12 12),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R Z7232 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4071 u12 12),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R Z5028 u12 12),Z1190,Z1190⟩,⟨Z1975,Z5801,Z1975,Z1975⟩,⟨(R u56 Z2852 56),(R Z7489 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z495,Z4274,Z495,Z495⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨Z3211,(R Z7633 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4488,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1502 29),Z5445,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6700 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3505,Z7771,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z4952 u12 12),Z1042,Z1042⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨(R u124 Z2663 124),Z7316,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4099 u12 12),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1241 72),Z5089,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u39 Z2031 39),Z6116,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2970 u60 60),Z7514,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z511,Z4314,Z511,Z511⟩,⟨Z1411,Z5335,Z1411,Z1411⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z6472 u24 24),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u124 Z3309 124),(R Z7652 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z905,Z4531,Z905,Z905⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R Z6958 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3575,Z7813,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3856,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R Z4973 u12 12),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1835 44),Z5679,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7429 u24 24) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨Z2107,Z6212,Z2107,Z2107⟩,⟨(R u124 Z3029 124),Z7540,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4367,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1448 124),Z5368,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7678 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z941,Z4587,Z941,Z941⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5516,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2519 113),(R Z7083 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3884,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1145,(R Z4997 u12 12),Z1145,Z1145⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨(R u56 Z2796 56),(R Z7455 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1352,Z5138,Z1352,Z1352⟩,⟨Z2170,(R Z6312 u80 80),Z2170,Z2170⟩,⟨(R u124 Z3091 124),(R Z7572 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z689,Z4432,Z689,Z689⟩,⟨(R u29 Z1475 29),Z5420,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z6613,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R Z7726 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z983,Z4655,Z983,Z983⟩,⟨Z1654,Z5545,Z1654,Z1654⟩,⟨(R u113 Z2552 113),(R Z7166 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1025 68),(R Z4916 u12 12),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1749,Z5602,Z1749,Z1749⟩,⟨(R u113 Z2612 113),Z7243,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4079 u12 12),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1197,(R Z5042 u12 12),Z1197,Z1197⟩,⟨(R u39 Z1984 39),Z5842,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7500 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z499,Z4278,Z499,Z499⟩,⟨Z1386,Z5186,Z1386,Z1386⟩,⟨(R Z2236 u108 108),Z6412,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7638 u24 24),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z802 u8 8) u12 12) u15 15),Z4496,(R (R (R Z802 u8 8) u12 12) u15 15),(R (R (R Z802 u8 8) u12 12) u15 15)⟩,⟨(R u29 Z1506 29),Z5453,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u44 Z2453 44),Z6887,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3527,Z7787,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u29 Z1056 29),(R Z4956 u12 12),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨(R Z2677 u120 120),(R Z7369 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z291,(R Z4104 u12 12),Z291,Z291⟩,⟨(R u29 Z1255 29),Z5093,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6136,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2987 124),Z7522,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4326,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1415,Z5345,Z1415,Z1415⟩,⟨(R u45 Z2301 45),(R Z6484 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R Z7657 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨(R u29 Z1564 29),Z5488,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7835,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1121 u24 24),(R Z4980 u12 12),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u68 Z1854 68),Z5701,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 Z2754 62),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z383 72),Z4147,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z6228,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3033 124),Z7544,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z594,Z4394,Z594,Z594⟩,⟨(R u124 Z1452 124),Z5376,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R Z7682 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z953,Z4596,Z953,Z953⟩,⟨(R (R Z1628 u24 24) u64 64),Z5523,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z7087,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z4050 u12 12),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1160,(R Z5005 u12 12),Z1160,Z1160⟩,⟨Z1945,Z5754,Z1945,Z1945⟩,⟨(R u39 Z2807 39),(R Z7462 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R (R Z6345 u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7576 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z696,Z4447,Z696,Z696⟩,⟨(R u93 Z1485 93),Z5425,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u126 126),(R Z6628 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3470,Z7735,Z3470,Z3470⟩⟩,⟨⟨Z988,Z4672,Z988,Z988⟩,⟨(R Z1658 u80 80),Z5553,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2556 113),Z7202,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5571,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7210,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4063 u12 12),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R Z1171 u24 24),(R Z5014 u12 12),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,Z5769,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7479 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4256,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1362,Z5152,Z1362,Z1362⟩,⟨Z2189,Z6365,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7607,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4467,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5434,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6672 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3493,(R Z7758 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z4941 u12 12),Z1030,Z1030⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z7290,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4086 u12 12),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1229,Z5076,Z1229,Z1229⟩,⟨(R u39 Z1998 39),Z6068,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2933 113),(R Z7506 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4291,Z504,Z504⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6440,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3255,(R Z7643 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4515,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6941 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3538,Z7803,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R Z4965 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5663,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7409 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4128,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1292 93),Z5102,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R Z6168 u64 64),Z2067,Z2067⟩,⟨Z3015,Z7531,Z3015,Z3015⟩⟩,⟨⟨(R u79 Z543 79),Z4343,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5356,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R Z7663 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z928,Z4563,Z928,Z928⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5502,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2512 113),Z7032,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R Z4986 u12 12),Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z5716,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7444 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4154,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2146,Z6256,Z2146,Z2146⟩,⟨(R u124 Z3079 124),(R Z7560 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4419,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1458 124),Z5385,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6584,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3417,Z7691,Z3417,Z3417⟩⟩,⟨⟨Z962,Z4603,Z962,Z962⟩,⟨Z1637,Z5532,Z1637,Z1637⟩,⟨(R u49 Z2529 49),(R Z7094 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z4908 u12 12),Z1017,Z1017⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z7227 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4067 u12 12),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R Z5022 u12 12),Z1180,Z1180⟩,⟨Z1972,Z5782,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R (R Z7485 u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z489,Z4264,Z489,Z489⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨(R u44 Z2197 44),Z6384,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4475,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5442,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2411 109),(R Z6688 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3500,(R Z7765 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1034 68),(R Z4946 u12 12),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u56 Z2647 56),(R Z7308 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4095 u12 12),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u72 Z1235 72),Z5083,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z2002 39),Z6088,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u62 Z2953 62),(R Z7510 u24 24),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z508,Z4310,Z508,Z508⟩,⟨Z1408,Z5326,Z1408,Z1408⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6456 u24 24),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3296 124),(R Z7649 u24 24),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z894,Z4526,Z894,Z894⟩,⟨(R u93 Z1532 93),Z5467,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6951,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3564,Z7809,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3850,Z88,Z88⟩,⟨Z1101,(R Z4969 u12 12),Z1101,Z1101⟩,⟨(R u44 Z1829 44),Z5671,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2738 56),(R Z7421 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4136,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1309,Z5106,Z1309,Z1309⟩,⟨(R (R Z2077 u103 103) u120 120),Z6196,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3023 u60 60),Z7536,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1443 124),Z5364,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z7674 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4568,Z933,Z933⟩,⟨(R u93 Z1592 93),Z5512,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z7068 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z4993 u12 12),Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7450 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨(R u44 Z2152 44),(R Z6292 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3085 124),(R Z7567 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z685,Z4425,Z685,Z685⟩,⟨(R u29 Z1470 29),Z5411,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6600 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3430,(R Z7711 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z971,Z4620,Z971,Z971⟩,⟨Z1647,Z5537,Z1647,Z1647⟩,⟨(R u113 Z2549 113),(R Z7127 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,(R Z4912 u12 12),Z1022,Z1022⟩,⟨Z1735,Z5598,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z7233 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4074 u12 12),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1193,(R Z5036 u12 12),Z1193,Z1193⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),Z7492,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z496,Z4275,Z496,Z496⟩,⟨Z1381,Z5177,Z1381,Z1381⟩,⟨Z2215,(R Z6400 u64 64),Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7634 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z793,Z4492,Z793,Z793⟩,⟨(R u29 Z1503 29),Z5447,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6704,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3506,Z7772,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4953 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5637,Z1800,Z1800⟩,⟨(R u124 Z2668 124),(R Z7319 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4100 u12 12),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u72 Z1244 72),Z5090,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u39 Z2032 39),(R Z6124 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),Z7517,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨Z1412,Z5340,Z1412,Z1412⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z6476 u24 24),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7654 u24 24),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z906,Z4534,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),(R Z6972 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3581,(R Z7814 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3857,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),(R Z4974 u12 12),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u68 Z1848 68),Z5687,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7430 u24 24) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,Z5114,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6216,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),Z7541,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4378,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1449 124),Z5372,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7679 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z943,Z4588,Z943,Z943⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z7084,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3885,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1146,(R Z5001 u12 12),Z1146,Z1146⟩,⟨Z1937,Z5738,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7458 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4169,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1353,Z5139,Z1353,Z1353⟩,⟨Z2179,(R Z6328 u80 80),Z2179,Z2179⟩,⟨(R u124 Z3093 124),(R Z7573 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z692,Z4434,Z692,Z692⟩,⟨(R u29 Z1477 29),Z5421,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R Z7729 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z984,Z4656,Z984,Z984⟩,⟨(R Z1655 u80 80),Z5546,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R Z4920 u12 12),Z1026,Z1026⟩,⟨Z1751,Z5603,Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z7284,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4080 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1198,(R Z5046 u12 12),Z1198,Z1198⟩,⟨(R u39 Z1986 39),Z5846,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u49 Z2895 49),(R Z7501 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z500,Z4280,Z500,Z500⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨(R Z2237 u108 108),Z6416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3237 u61 61),(R Z7639 u24 24),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z830,Z4510,Z830,Z830⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5454,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2459 u64 64),(R Z6905 u24 24),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3528,Z7789,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1070 93),(R Z4957 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5654,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,(R Z4118 u12 12),Z292,Z292⟩,⟨(R u29 Z1267 29),Z5095,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6140,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2988 124),Z7523,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4327,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1418,Z5347,Z1418,Z1418⟩,⟨(R u45 Z2303 45),(R Z6485 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,(R Z7658 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z921,Z4551,Z921,Z921⟩,⟨(R u29 Z1566 29),Z5489,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6988,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7844,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R Z4981 u12 12),Z1124,Z1124⟩,⟨Z1856,Z5708,Z1856,Z1856⟩,⟨Z2770,(R Z7434 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4148,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨Z2133,(R Z6232 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3034 124),(R Z7545 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u68 Z599 68),Z4399,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u124 Z1454 124),Z5377,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,(R Z7683 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z954,Z4598,Z954,Z954⟩,⟨(R Z1629 u64 64),Z5525,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4051 u12 12),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1165,(R Z5006 u12 12),Z1165,Z1165⟩,⟨Z1946,Z5755,Z1946,Z1946⟩,⟨Z2828,(R Z7463 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5147,Z1357,Z1357⟩,⟨(R Z2185 u108 108),(R Z6353 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z714,Z4450,Z714,Z714⟩,⟨(R u93 Z1486 93),Z5426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3471,(R Z7740 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z989,Z4675,Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7203 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30790 ok30790)
