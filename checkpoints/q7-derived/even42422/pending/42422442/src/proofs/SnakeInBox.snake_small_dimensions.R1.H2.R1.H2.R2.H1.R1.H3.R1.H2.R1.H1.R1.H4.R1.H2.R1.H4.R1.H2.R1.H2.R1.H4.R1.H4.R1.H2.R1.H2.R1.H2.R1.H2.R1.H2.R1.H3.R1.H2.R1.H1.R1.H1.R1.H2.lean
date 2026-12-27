import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967723868206) (lf 57349) (lf 57349)) (node (lf 90673421238057828838834188) (lf 7969732111551181389844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564352149) (lf 1157564759124345056)) (node (node (lf 900803498022609028) (lf 8265006136212335362102) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101716973625493) (lf 1153040263003439142) (lf 101716973625493) (lf 101716973625493)) (lf 9224371956932425629850) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 85222217875478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2056383) (lf 7449976939) (lf 12080144436)) (node (node (lf 6510092317) (lf 1130537661385048152) (lf 6510092317) (lf 6510092317)) (lf 8412634141899923931268) (lf 8523800631) (lf 7084333429808762830864))) (node (node (node (lf 1597579) (lf 13423263798) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 747687703466000420) (lf 61026184060943) (lf 61026184060943)) (lf 1098999269451923604) (lf 3244303)) (node (node (lf 95117487743109) (lf 738675560167014408) (lf 95117487743109) (lf 95117487743109)) (lf 93696104703966975552176150) (lf 8523604055) (lf 3449251)) (node (node (lf 47832447000599) (lf 1130504672680280102) (lf 47832447000599) (lf 47832447000599)) (lf 8389107757) (lf 139104396091565) (lf 1966147)) (node (node (lf 1026919682631049378) (lf 9002758780282980319240) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 118760746303684) (lf 974905) (lf 1134990677302804504))) (node (node (node (lf 7231862348606289805445) (lf 16913072252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416622125) (lf 828752496758816804) (lf 35737416622125) (lf 35737416622125)) (lf 1777753) (lf 3391797)) (node (node (lf 96216999387271) (lf 1130537656016338952) (lf 96216999387271) (lf 96216999387271)) (lf 31339772813337) (lf 140752589652184) (lf 3506559)) (node (node (lf 1253401) (lf 138001997414448) (lf 1253401) (lf 1253401)) (lf 12953575599) (lf 17114734831) (lf 819754099167117364)) (node (node (lf 319525) (lf 7969741114352389636108) (lf 319525) (lf 319525)) (lf 100344827939107644646129676) (lf 114852565098911132447113276) (lf 7896125281440327368728))) (node (node (node (lf 13355901063) (lf 8264952087519248678956) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 140748494864420) (lf 16308920467) (lf 16308920467)) (lf 778267) (lf 3178821)) (node (node (lf 44533509398541) (lf 1130537656284774412) (lf 44533509398541) (lf 44533509398541)) (lf 106115288703129) (lf 8929278100447367282850) (lf 1144003925751349272)) (node (node (lf 119309428007049) (lf 1130538758749208632) (lf 119309428007049) (lf 119309428007049)) (lf 581699) (lf 16577880275) (lf 1134986279256293392)) (node (node (lf 3020251147) (lf 1153011674090078222) (lf 3020251147) (lf 3020251147)) (lf 130855441318030) (lf 141304358887615) (lf 1008900880973791260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659421818926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 1153055654958497812) (lf 130304812884133) (lf 130304812884133)) (lf 16443482329) (lf 1157563658807279808)) (node (node (lf 7453250302387237781643) (lf 1008916280579457088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 972878680487821360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8389369933) (lf 3375457)) (node (node (lf 29139004465157) (lf 137999715532836) (lf 29139004465157) (lf 29139004465157)) (lf 1400987) (lf 16040943787) (lf 12885450816)) (node (node (lf 6510092305) (lf 1130538762775740532) (lf 6510092305) (lf 6510092305)) (lf 1468220762288046086) (lf 140204310421687) (lf 1008916277358231568))) (node (node (node (lf 872488965) (lf 16107618358) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 9076545771971115532324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 65426915254295) (lf 3424537)) (node (node (lf 774698310208405636) (lf 137997836484616) (lf 774698310208405636) (lf 774698310208405636)) (lf 101717107859607) (lf 1827031) (lf 3375485)) (node (node (lf 100615582834835) (lf 91269867634726) (lf 100615582834835) (lf 100615582834835)) (lf 16980123837) (lf 9298240007368016167084) (lf 16913031292)) (node (node (lf 1368103) (lf 140746615554056) (lf 1368103) (lf 1368103)) (lf 118760746303624) (lf 7852466233) (lf 100065759117336))) (node (node (node (lf 1543626759) (lf 138552156323916) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 9076626836764408348708) (lf 4362477613) (lf 4362477613)) (lf 6510288921) (lf 3408183)) (node (node (lf 11745222791) (lf 738675560435449868) (lf 11745222791) (lf 11745222791)) (lf 3825655833) (lf 1990885) (lf 774708755769425936)) (node (node (lf 1677910025) (lf 138003205521456) (lf 1677910025) (lf 1677910025)) (lf 17114325167) (lf 17114718439) (lf 1135007172595253302)) (node (node (lf 466983) (lf 1098955282677366796) (lf 466983) (lf 466983)) (lf 130305886822541) (lf 9445872513900345131228) (lf 11677319196))) (node (node (node (lf 9739988966106397196292) (lf 9371954890327439704108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140480991253) (lf 9076770951952484466724) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 3342661)) (node (node (lf 79724190736521) (lf 1130494775464869902) (lf 79724190736521) (lf 79724190736521)) (lf 105565532881048) (lf 16443547845) (lf 94568939094044)) (node (node (lf 972878684850667656) (lf 1062957274601717828) (lf 972878684850667656) (lf 972878684850667656)) (lf 1630403) (lf 7852679221) (lf 98965710602256)) (node (node (lf 15772000427) (lf 972855590743572494) (lf 15772000427) (lf 15772000427)) (lf 53331750395921) (lf 9445881521099197104318) (lf 1135019264605519900)))) (node (node (node (node (lf 1335429) (lf 139649654702126) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 7231862349700968775702) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16443449493) (lf 3449251)) (node (node (lf 42333143965709) (lf 131956429357152) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 1071975465952673840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101305037) (lf 3309923)) (node (node (lf 99516071190661) (lf 90170356006948) (lf 99516071190661) (lf 99516071190661)) (lf 4362575925) (lf 1639370194860736556) (lf 13691805772)) (node (node (lf 1400995) (lf 7969732104954111623176) (lf 1400995) (lf 1400995)) (lf 127008023060679) (lf 140204310192311) (lf 8265105194513416765456))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 891802890870849572) (lf 131404458746023) (lf 131404458746023)) (lf 135804250415303) (lf 3490077)) (node (node (lf 918828891648401540) (lf 891797947497889800) (lf 918828891648401540) (lf 918828891648401540)) (lf 7010591510958326464662) (lf 6510288977) (lf 3473789)) (node (node (lf 118209782161559) (lf 1062940781927301158) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 69826438324271) (lf 810742501865848876)) (node (node (lf 127005875364007) (lf 6051198665889813790732) (lf 127005875364007) (lf 127005875364007)) (lf 13758980235) (lf 1040507) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (node (lf 7717953587) (lf 891802891542118436) (lf 7717953587) (lf 7717953587)) (lf 14564384921) (lf 3473723)) (node (node (lf 44531361898505) (lf 137998104920076) (lf 44531361898505) (lf 44531361898505)) (lf 4362543157) (lf 1990887) (lf 1134996725959720976)) (node (node (lf 5972893717) (lf 138005084799024) (lf 5972893717) (lf 5972893717)) (lf 141300197744825) (lf 140753663541484) (lf 138554572562556)) (node (node (lf 401445) (lf 6125057700878335901710) (lf 401445) (lf 401445)) (lf 1062970472097464460) (lf 9335178535360133824700) (lf 1638428))) (node (node (node (lf 84122371432581) (lf 1008916279371497518) (lf 84122371432581) (lf 84122371432581)) (node (lf 93091568025198314593337380) (lf 828753594659766310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827019) (lf 3260743)) (node (node (lf 9731948684) (lf 1062934733740933134) (lf 9731948684) (lf 9731948684)) (lf 1564861) (lf 16577847527) (lf 16107462684)) (node (node (lf 1269899) (lf 138001997496390) (lf 1269899) (lf 1269899)) (lf 178125984538690) (lf 16443662517) (lf 112159850332176)) (node (node (lf 1417261) (lf 8781623034677966864398) (lf 1417261) (lf 1417261)) (lf 1761491) (lf 141304359002305) (lf 1144037459110920220)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 747687701318516772) (lf 1433647) (lf 1433647)) (lf 1098999269854691524) (lf 3211529)) (node (node (lf 81000833945388945089052676) (lf 698134917183275016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424633159703) (lf 1153056759033544792) (lf 65424633159703) (lf 65424633159703)) (lf 16980353229) (lf 3285391)) (node (node (lf 810731505810817156) (lf 1098968479434702884) (lf 810731505810817156) (lf 810731505810817156)) (lf 4094074925) (lf 139104396091621) (lf 15033172035)) (node (node (lf 99517413499013) (lf 747672308155727880) (lf 99517413499013) (lf 99517413499013)) (lf 119310502125765) (lf 1112522164304265398) (lf 774702701744455704))) (node (node (node (lf 11074117765) (lf 13691846732) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 1107975676205858852) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9076798002144061571270) (lf 3457325)) (node (node (lf 9961448974183116652550) (lf 1130522262853320712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9076653869361651826838) (lf 123709958095064) (lf 3383707)) (node (node (lf 963853893275631750) (lf 138001057775664) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228309039) (lf 132507192090799) (lf 1135001675037114412)) (node (node (lf 1035927981061849222) (lf 9002749775282748817420) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928820162629) (lf 2056427) (lf 139648178307096))) (node (node (node (lf 10134610055) (lf 139653010145376) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 1153030367264423972) (lf 12148170899) (lf 12148170899)) (lf 14564270233) (lf 3408193)) (node (node (lf 1140957193) (lf 85221547048972) (lf 1140957193) (lf 1140957193)) (lf 466969) (lf 1925315) (lf 774708756306296856)) (node (node (lf 119307280507017) (lf 1130511270958104632) (lf 119307280507017) (lf 119307280507017)) (lf 140750441922748) (lf 17181843694) (lf 9663905808)) (node (node (lf 401417) (lf 738668409583337486) (lf 401417) (lf 401417)) (lf 14966907023) (lf 14093884496544365527102) (lf 1966108))) (node (node (node (lf 684626317392527492) (lf 8265060178308352278580) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 134702591025331) (lf 1107976775717486630) (lf 134702591025331) (lf 134702591025331)) (lf 2056403) (lf 3211601)) (node (node (lf 1543675923) (lf 85222083657748) (lf 1543675923) (lf 1543675923)) (lf 2056381) (lf 16577781927) (lf 13087637548)) (node (node (lf 4362313753) (lf 138005084799056) (lf 4362313753) (lf 4362313753)) (lf 112713432342661) (lf 16443547829) (lf 138548129792016)) (node (node (lf 59926403915789) (lf 6125057704176870785044) (lf 59926403915789) (lf 59926403915789)) (lf 14430134419) (lf 141304224686305) (lf 13423181868))))) (node (node (node (node (node (lf 90117) (lf 100067235512366) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 7969741118750436147220) (lf 95119232770189) (lf 95119232770189)) (lf 16443400389) (lf 1157564759124345024)) (node (node (lf 1006739467) (lf 1008916279908368438) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 1153056755678101542) (lf 134702591025317) (lf 134702591025317)) (lf 6510321741) (lf 3391835)) (node (node (lf 1220629) (lf 747687708499165220) (lf 1220629) (lf 1220629)) (lf 1466539) (lf 16040960235) (lf 12215148598)) (node (node (lf 4362280977) (lf 1108004265991782488) (lf 4362280977) (lf 4362280977)) (lf 1630279) (lf 7986667575) (lf 1080969473349386256))) (node (node (node (lf 1335443) (lf 112162400469046) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 7969741127546529169444) (lf 61026049810471) (lf 61026049810471)) (lf 1098999269854576788) (lf 3260687)) (node (node (lf 112709673787525) (lf 747682759421771784) (lf 112709673787525) (lf 112709673787525)) (lf 93696104730989123407757334) (lf 15101321431) (lf 3539321)) (node (node (lf 10256632912558071889926) (lf 882796796832153638) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8389107741) (lf 132507057627309) (lf 1966275)) (node (node (lf 1026915284114751620) (lf 1153012773199069192) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 972888033719779464) (lf 7986683961) (lf 94568200896536))) (node (node (node (lf 1543577607) (lf 17047289982) (lf 1543577607) (lf 1543577607)) (node (lf 26941189365777) (lf 7969822192339821985828) (lf 26941189365777) (lf 26941189365777)) (lf 6510288983) (lf 3424565)) (node (node (lf 9731956871) (lf 1130538755527983112) (lf 9731956871) (lf 9731956871)) (lf 3825655861) (lf 1594336947366019106) (lf 3539327)) (node (node (lf 1677910037) (lf 10402529328) (lf 1677910037) (lf 1677910037)) (lf 17114341567) (lf 140203907735727) (lf 131953476263988)) (node (node (lf 3825606695) (lf 9076545758776975998988) (lf 3825606695) (lf 3825606695)) (lf 130305886871749) (lf 141304224719085) (lf 8265105198911463276568))) (node (node (node (lf 13356032135) (lf 8265006130714777223212) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 8707836070477622345764) (lf 1482805) (lf 1482805)) (lf 104576584825608356753915930) (lf 3195205)) (node (node (lf 3288473609) (lf 1130538755796418572) (lf 3288473609) (lf 3288473609)) (lf 105565532897460) (lf 16443613413) (lf 1335324)) (node (node (lf 828746454143238280) (lf 891820488761327684) (lf 828746454143238280) (lf 828746454143238280)) (lf 614467) (lf 16577880243) (lf 1143993478645252112)) (node (node (lf 7181017131) (lf 7969741115451901263886) (lf 7181017131) (lf 7181017131)) (lf 130856783528078) (lf 9445881521099734106334) (lf 1008911876090232860)))) (node (node (node (node (lf 1106053) (lf 123156980039726) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 6125057705276382412822) (lf 130303739076749) (lf 130303739076749)) (lf 14832836757) (lf 3227907)) (node (node (lf 1155085) (lf 131955087179852) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1107986671322202160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241755165) (lf 3490145)) (node (node (lf 99516071190675) (lf 882795697320525860) (lf 99516071190675) (lf 99516071190675)) (lf 2056363) (lf 9224444023324234301610) (lf 13087801408)) (node (node (lf 417827) (lf 140753998405750) (lf 417827) (lf 417827)) (lf 14430052551) (lf 135805995245751) (lf 131954818285584))) (node (node (node (lf 4630618117) (lf 13423345728) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 1153012775078117412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 65426780905495) (lf 3375389)) (node (node (lf 918813498284261508) (lf 1130504670667014152) (lf 918813498284261508) (lf 918813498284261508)) (lf 135802102669479) (lf 17114587351) (lf 3391869)) (node (node (lf 118207768879251) (lf 137999850012710) (lf 118207768879251) (lf 118207768879251)) (lf 12685058221) (lf 8855504637150434525356) (lf 17046986878)) (node (node (lf 3691372583) (lf 6051171644292049518604) (lf 3691372583) (lf 3691372583)) (lf 118760746287240) (lf 729145) (lf 105563317338136))) (node (node (node (lf 4764852231) (lf 139651667968076) (lf 4764852231) (lf 4764852231)) (node (lf 3288702993) (lf 1153022670682914852) (lf 3288702993) (lf 3288702993)) (lf 1549291054346977304) (lf 3424567)) (node (node (lf 783705509597364358) (lf 747682759690207244) (lf 783705509597364358) (lf 783705509597364358)) (lf 466999) (lf 1876163) (lf 810737552788455440)) (node (node (lf 5972893719) (lf 129752774836272) (lf 5972893719) (lf 5972893719)) (lf 1144019871287656622) (lf 17114718383) (lf 1144021519950659638)) (node (node (lf 319497) (lf 140746883989516) (lf 319497) (lf 319497)) (lf 130306960629901) (lf 9445872513900345131196) (lf 12080021532))) (node (node (node (lf 84122371432583) (lf 1135039059036438572) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412501) (lf 1153040262869221412) (lf 64324987412501) (lf 64324987412501)) (lf 2056413) (lf 3162439)) (node (node (lf 79724123619464) (lf 85221681004558) (lf 79724123619464) (lf 79724123619464)) (lf 516147) (lf 16443547813) (lf 98966985670684)) (node (node (lf 972878684850651272) (lf 1071964473856475204) (lf 972878684850651272) (lf 972878684850651272)) (lf 1663171) (lf 8389566517) (lf 100065222246416)) (node (node (lf 11745452171) (lf 7969822180245194080270) (lf 11745452171) (lf 11745452171)) (lf 184724396580940) (lf 9408965512754617893054) (lf 131955757334556)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 738672807629848598) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16443482309) (lf 3514795)) (node (node (lf 42334217707533) (lf 9371954907919625748556) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 1108004263508508720) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980386013) (lf 3342691)) (node (node (lf 10268876933) (lf 137999715794980) (lf 10268876933) (lf 10268876933)) (lf 4362575917) (lf 139104396091627) (lf 14362632278)) (node (node (lf 1466531) (lf 9002749773083725561864) (lf 1466531) (lf 1466531)) (lf 15503909063) (lf 1144050111280365782) (lf 1080981567977472016))) (node (node (node (lf 11074084997) (lf 16107700288) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 90165322580004) (lf 131403384938639) (lf 131403384938639)) (lf 119311441649815) (lf 3522845)) (node (node (lf 1171471) (lf 1130512367248523272) (lf 1171471) (lf 1171471)) (lf 9076653869361651925158) (lf 12986944728738600517712) (lf 3506557)) (node (node (lf 118209782145171) (lf 1130534359494672422) (lf 118209782145171) (lf 118209782145171)) (lf 4362592311) (lf 201218077835310) (lf 109962706837548)) (node (node (lf 819750800901554310) (lf 6051207673089068548108) (lf 819750800901554310) (lf 819750800901554310)) (lf 1925323) (lf 2072827) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (node (lf 3691405331) (lf 7969885242734605287460) (lf 3691405331) (lf 3691405331)) (lf 119311441666201) (lf 3522875)) (node (node (lf 3288473615) (lf 882790748511567884) (lf 3288473615) (lf 3288473615)) (lf 466997) (lf 1892547) (lf 10939990040)) (node (node (lf 5972893705) (lf 135250333057072) (lf 5972893705) (lf 5972893705)) (lf 141300197728441) (lf 140753663541484) (lf 1144052854756982908)) (node (node (lf 466981) (lf 738668407435853838) (lf 466981) (lf 466981)) (lf 8707854107422429315212) (lf 2089087) (lf 13690830876))) (node (node (node (lf 110510650499205) (lf 1080976072432517166) (lf 110510650499205) (lf 110510650499205)) (node (lf 93091568025198314593337364) (lf 91264834207782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2056415) (lf 3342663)) (node (node (lf 9731948680) (lf 698140415546802196) (lf 9731948680) (lf 9731948680)) (lf 1548467) (lf 16040911047) (lf 138549404860444)) (node (node (lf 1946329101) (lf 138003205521488) (lf 1946329101) (lf 1946329101)) (lf 1459208065340948484) (lf 16980549861) (lf 117657408552976)) (node (node (lf 26941055082509) (lf 9002983963562884136974) (lf 26941055082509) (lf 26941055082509)) (lf 1990867) (lf 141304358904033) (lf 139654083887132)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 6789149506826970382372) (lf 26941189349415) (lf 26941189349415)) (lf 990910679371776148) (lf 3326217)) (node (node (lf 95117487743115) (lf 698136016694919176) (lf 95117487743115) (lf 95117487743115)) (lf 93694038668630720082395158) (lf 1826911) (lf 3482023)) (node (node (lf 1237015) (lf 1107975678689460260) (lf 1237015) (lf 1237015)) (lf 4094074909) (lf 132507057823949) (lf 15033983072)) (node (node (lf 125906229502117) (lf 6789149491433807593480) (lf 125906229502117) (lf 125906229502117)) (lf 110514274869385) (lf 1144050110474928310) (lf 864774695634042904))) (node (node (node (lf 13221601413) (lf 14362935382) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 140748494602276) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8191327264458147414166) (lf 3359023)) (node (node (lf 1215997189231337478) (lf 1062934733338279944) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 9076653868811560468630) (lf 1153045214564942040) (lf 3408255)) (node (node (lf 963870386017198226) (lf 107762541953072) (lf 963870386017198226) (lf 963870386017198226)) (lf 8523341879) (lf 140203907735783) (lf 810743601377476654)) (node (node (lf 8486322024707295297670) (lf 1153011673955860492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535388872717) (lf 2072701) (lf 8264952076524132401176))) (node (node (node (lf 11208351879) (lf 16913399932) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 972867685371740196) (lf 16308936883) (lf 16308936883)) (lf 123709622395033) (lf 3473729)) (node (node (lf 44531361882121) (lf 1130522263121756172) (lf 44531361882121) (lf 44531361882121)) (lf 106115288719541) (lf 1925283) (lf 810737553325326360)) (node (node (lf 119309428007063) (lf 101165472284728) (lf 119309428007063) (lf 119309428007063)) (lf 140750441922744) (lf 17181843692) (lf 864770297587531792)) (node (node (lf 466953) (lf 7969732108252646506510) (lf 466953) (lf 466953)) (lf 16040648847) (lf 141304358953199) (lf 16912449564))) (node (node (node (lf 900799099506311300) (lf 8265105214304626065460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573477) (lf 140748628820006) (lf 134702322573477) (lf 134702322573477)) (lf 1728667) (lf 3244369)) (node (node (lf 10134659219) (lf 1062934734143586324) (lf 10134659219) (lf 10134659219)) (lf 1564851) (lf 15503777959) (lf 11678277678)) (node (node (lf 6509797401) (lf 135250333057104) (lf 6509797401) (lf 6509797401)) (lf 13490495621) (lf 1135041812513980596) (lf 139647641436176)) (node (node (lf 90671650296583557193433100) (lf 738671705970737172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16309182611) (lf 141304224686273) (lf 112161729380396))))) (node (node (node (node (node (lf 90119) (lf 105564793733166) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 9002758786880050085908) (lf 130303739125925) (lf 130303739125925)) (lf 14161584277) (lf 1157564759124213952)) (node (node (lf 9597722763) (lf 8265105215404137693238) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 891813885987192880) (lf 134702591025301) (lf 134702591025301)) (lf 8389402717) (lf 3490139)) (node (node (lf 29139004465171) (lf 1130494776941264932) (lf 29139004465171) (lf 29139004465171)) (lf 1466523) (lf 15906726091) (lf 12214362166)) (node (node (lf 6509764625) (lf 1130538760896692312) (lf 6509764625) (lf 6509764625)) (lf 1468220762288046086) (lf 69826975031351) (lf 9298023783451228373008))) (node (node (node (lf 7158066364012550996100) (lf 117659958689846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 8781397866791225835556) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 3211543)) (node (node (lf 112711552868493) (lf 1130494775062216712) (lf 112711552868493) (lf 112711552868493)) (lf 101717107957927) (lf 1843423) (lf 3187075)) (node (node (lf 10256777027746147745798) (lf 1130511269750145062) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12953559221) (lf 139104127590573) (lf 16912769148)) (node (node (lf 1026919682161262724) (lf 828737101985349640) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 110514207752328) (lf 958553) (lf 95667712540696))) (node (node (node (lf 2617319431) (lf 123158993305676) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 8707691955289546227748) (lf 4362477615) (lf 4362477615)) (lf 53332287348761) (lf 3522869)) (node (node (lf 11745239183) (lf 698136016963354636) (lf 11745239183) (lf 11745239183)) (lf 4362543159) (lf 1892581) (lf 734170311808974864)) (node (node (lf 13745439023113) (lf 16844980272) (lf 13745439023113) (lf 13745439023113)) (lf 12819292335) (lf 16175194287) (lf 1144013272338382900)) (node (node (lf 3288653833) (lf 76971183046668) (lf 3288653833) (lf 3288653833)) (lf 130305886871693) (lf 141304224653533) (lf 1080981568514342936))) (node (node (node (lf 7305658333200028598407) (lf 8265060173910305767468) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579237) (lf 8781623046772594769956) (lf 31339638579237) (lf 31339638579237)) (lf 1827037) (lf 3227973)) (node (node (lf 5435957257) (lf 738675560569667598) (lf 5435957257) (lf 5435957257)) (lf 101717040857240) (lf 15906676933) (lf 548892)) (node (node (lf 972861642219094152) (lf 1130512371275055172) (lf 972861642219094152) (lf 972861642219094152)) (lf 680003) (lf 9224480056519836713138) (lf 94567664025616)) (node (node (lf 11745468587) (lf 828740400520232974) (lf 11745468587) (lf 11745468587)) (lf 130856783495310) (lf 9445881521099734106302) (lf 1144019866924613660)))) (node (node (node (node (lf 1138821) (lf 16107552814) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 738672805482364950) (lf 130304812884109) (lf 130304812884109)) (lf 16443449541) (lf 3293443)) (node (node (lf 42333143932939) (lf 1008923977697722454) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759956) (lf 140749836845104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389369885) (lf 3514795)) (node (node (lf 10268876947) (lf 891802896575283236) (lf 10268876947) (lf 10268876947)) (lf 2056347) (lf 1941613) (lf 1638435)) (node (node (lf 1351843) (lf 738665108900970504) (lf 1351843) (lf 1351843)) (lf 15503794375) (lf 140204310323415) (lf 8265060158517142978576))) (node (node (node (lf 4630683653) (lf 112163071557696) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 828752495148138532) (lf 96218744414351) (lf 96218744414351)) (lf 119311441748119) (lf 3391773)) (node (node (lf 918828891648401546) (lf 882790748243132424) (lf 918828891648401546) (lf 918828891648401546)) (lf 135802102669463) (lf 2089183) (lf 3416479)) (node (node (lf 100615582834823) (lf 972868789379727398) (lf 100615582834823) (lf 100615582834823)) (lf 16980091061) (lf 9298226494919463764140) (lf 17046683715)) (node (node (lf 3691307015) (lf 639588116121894924) (lf 3691307015) (lf 3691307015)) (lf 1679563) (lf 1693418338862694456) (lf 13423018008))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 7305793448880598712356) (lf 1466419) (lf 1466419)) (lf 15101272279) (lf 3359035)) (node (node (lf 1187857) (lf 1130494775330652172) (lf 1187857) (lf 1187857)) (lf 3825655833) (lf 1876131) (lf 918841536031588368)) (node (node (lf 48929945346057) (lf 138004682096688) (lf 48929945346057) (lf 48929945346057)) (lf 1581121) (lf 9372026984762366017710) (lf 16107765955)) (node (node (lf 3825606693) (lf 140746884251660) (lf 3825606693) (lf 3825606693)) (lf 1062970472097464516) (lf 9445872513900345000124) (lf 12214255644))) (node (node (node (lf 110510650499207) (lf 8264961095818015064110) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638464533) (lf 1153055656032239652) (lf 31339638464533) (lf 31339638464533)) (lf 1810587) (lf 3211591)) (node (node (lf 79724123619464) (lf 137998239137806) (lf 79724123619464) (lf 79724123619464)) (lf 417835) (lf 15369543845) (lf 112163272884252)) (node (node (lf 237595) (lf 1130537660042870852) (lf 237595) (lf 237595)) (lf 1728707) (lf 16980549875) (lf 105562780467216)) (node (node (lf 15772016811) (lf 9002839848374808018958) (lf 15772016811) (lf 15772016811)) (lf 184723389906960) (lf 141304359002353) (lf 131956428505116)))) (node (node (node (node (lf 1138823) (lf 13423247412) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 7969732112650693017622) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14832672917) (lf 3547567)) (node (node (lf 42333143932933) (lf 9371954913417183887446) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 140753998102576) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3309933)) (node (node (lf 12147957909) (lf 972867689868099620) (lf 12147957909) (lf 12147957909)) (lf 4362575901) (lf 132507057873101) (lf 15033172003)) (node (node (lf 1351717) (lf 9076536749378697986056) (lf 1351717) (lf 1351717)) (lf 14430036103) (lf 1144050111280365750) (lf 1135039057157390352))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 972867685371478052) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804250415255) (lf 3375405)) (node (node (lf 9961448974183116652550) (lf 85221278613512) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9076653869361651925142) (lf 141302345490649) (lf 3539325)) (node (node (lf 118209782145159) (lf 1130537658029604902) (lf 118209782145159) (lf 118209782145159)) (lf 4362592303) (lf 140203907735787) (lf 918828892922937388)) (node (node (lf 1035927981531652258) (lf 738667307924226060) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1663115) (lf 2089211) (lf 16107372568))) (node (node (node (lf 11208302727) (lf 16107962464) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 9002902910864219226148) (lf 7717969971) (lf 7717969971)) (lf 15101272265) (lf 3350935)) (node (node (lf 5435957263) (lf 1130511268005314572) (lf 5435957263) (lf 5435957263)) (lf 3825639449) (lf 1892515) (lf 10201096216)) (node (node (lf 84628054252196339615170568) (lf 138005219033136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115624304824) (lf 16175186156) (lf 684626310076760080)) (node (node (lf 303113) (lf 6789140487533087719438) (lf 303113) (lf 303113)) (lf 1062970472097415308) (lf 14093884496544902529086) (lf 14362001436))) (node (node (node (lf 110511187370117) (lf 8264961099116549947444) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593222676) (lf 972868784883105830) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1826971) (lf 3457357)) (node (node (lf 9731932296) (lf 738675560972320788) (lf 9731932296) (lf 9731932296)) (lf 1548459) (lf 16040911015) (lf 138551552344092)) (node (node (lf 85837127663780156267462668) (lf 129752774836304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 178125514752004) (lf 139104664461493) (lf 123154966773776)) (node (node (lf 59926672416805) (lf 9076770939857856561166) (lf 59926672416805) (lf 59926672416805)) (lf 1728659) (lf 141304358904001) (lf 95669054717996)))) (node (node (node (node (lf 1204363) (lf 16107601972) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 7231871364596804927524) (lf 26941189316623) (lf 26941189316623)) (lf 1098999269854691476) (lf 3244301)) (node (node (lf 112709673787531) (lf 698139315229851656) (lf 112709673787531) (lf 112709673787531)) (lf 93696104730989123407855654) (lf 6510338135) (lf 3252619)) (node (node (lf 47830433718291) (lf 91269867372582) (lf 47830433718291) (lf 47830433718291)) (lf 8389107765) (lf 132507057823917) (lf 1966115)) (node (node (lf 125906229436549) (lf 747672310303211528) (lf 125906229436549) (lf 125906229436549)) (lf 119310502125705) (lf 974965) (lf 963853888912588824))) (node (node (node (lf 11074183301) (lf 15034024032) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 7231952429390097743908) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076798002144061571222) (lf 3457327)) (node (node (lf 96216999387275) (lf 1130533257969762312) (lf 96216999387275) (lf 96216999387275)) (lf 1515577) (lf 140752589668572) (lf 3441023)) (node (node (lf 963870386017198214) (lf 138001863180336) (lf 963870386017198214) (lf 963870386017198214)) (lf 8523341871) (lf 16175194343) (lf 878301994572759086)) (node (node (lf 3288653861) (lf 747674507178983436) (lf 3288653861) (lf 3288653861)) (lf 59928820162573) (lf 14020088513050675216444) (lf 8265006119719660945432))) (node (node (node (lf 13355835527) (lf 17047617662) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 1098968476817162276) (lf 12282388627) (lf 12282388627)) (lf 1008925627905540248) (lf 3522881)) (node (node (lf 3288473613) (lf 1062934733606715404) (lf 3288473613) (lf 3288473613)) (lf 101717107974297) (lf 1990851) (lf 131952335323160)) (node (node (lf 101715094446217) (lf 138001057972280) (lf 101715094446217) (lf 101715094446217)) (lf 140750441906360) (lf 16577896691) (lf 1008885487810871312)) (node (node (lf 1400875) (lf 9002749776382260445198) (lf 1400875) (lf 1400875)) (lf 130856783528134) (lf 141304358953151) (lf 17046683676))) (node (node (node (lf 900803497552822404) (lf 9298167918430513791028) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447589) (lf 9076626837863919976486) (lf 103916265447589) (lf 103916265447589)) (lf 2056395) (lf 3178841)) (node (node (lf 12013707411) (lf 1071941933398343700) (lf 12013707411) (lf 12013707411)) (lf 1564843) (lf 1108016365720617126) (lf 13087653934)) (node (node (lf 4362313745) (lf 138005219033168) (lf 4362313745) (lf 4362313745)) (lf 15369609413) (lf 2023543) (lf 7527046280379342618640)) (node (node (lf 90673421238059478307651620) (lf 6789140490831622602772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564352197) (lf 141304224555201) (lf 123156845821996))))) (node (node (node (node (node (lf 155659) (lf 13423198254) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 1098959680723877908) (lf 130303739125901) (lf 130303739125901)) (lf 16443400341) (lf 1157564758318907584)) (node (node (lf 11476770955) (lf 9371954895824997842998) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 101160438923312) (lf 134702322458773) (lf 134702322458773)) (lf 6510321693) (lf 3318163)) (node (node (lf 29139004497941) (lf 90170355744804) (lf 29139004497941) (lf 29139004497941)) (lf 2056371) (lf 15906726059) (lf 12886237248)) (node (node (lf 6510092313) (lf 1130537662727225452) (lf 6510092313) (lf 6510092313)) (lf 179225160597510) (lf 140204310421719) (lf 9371810759746200797200))) (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 9002758795676143108132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 48934106488855) (lf 3277079)) (node (node (lf 112711552835717) (lf 85221278351368) (lf 112711552835717) (lf 112711552835717)) (lf 105015777091751) (lf 17114603743) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 1130512369261789222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12953559213) (lf 9298240007368016167116) (lf 16912449603)) (node (node (lf 8412526040113556504708) (lf 1098953083654111240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 972888033719779464) (lf 958521) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 16107798604) (lf 4764803079) (lf 4764803079)) (node (lf 3288719377) (lf 9002839860469435924516) (lf 3288719377) (lf 3288719377)) (lf 5973401625) (lf 3359031)) (node (node (lf 11745222795) (lf 1130484879725854732) (lf 11745222795) (lf 11745222795)) (lf 4362543159) (lf 1925349) (lf 13087408144)) (node (node (lf 48929945346069) (lf 118757658394672) (lf 48929945346069) (lf 48929945346069)) (lf 17114325175) (lf 17114718443) (lf 963877534855512118)) (node (node (lf 401447) (lf 1062926485121531916) (lf 401447) (lf 401447)) (lf 130306960629957) (lf 141304224653501) (lf 11543085084))) (node (node (node (lf 1122313) (lf 1080976072298299436) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 9002983975657512042532) (lf 31339638579221) (lf 31339638579221)) (lf 1810643) (lf 3293509)) (node (node (lf 5436219409) (lf 1130493675953225742) (lf 5436219409) (lf 5436219409)) (lf 105565532897432) (lf 15906676901) (lf 1597468)) (node (node (lf 972878684850667668) (lf 107762542051396) (lf 972878684850667668) (lf 972878684850667668)) (lf 1614019) (lf 2007157) (lf 95667175669776)) (node (node (lf 11611234443) (lf 78070694674446) (lf 11611234443) (lf 11611234443)) (lf 1071978770662473870) (lf 9445881521099733975230) (lf 1008918473160097820)))) (node (node (node (node (lf 1204357) (lf 138550143057966) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 6789140491931134230550) (lf 846771849111306380) (lf 846771849111306380)) (lf 14564237461) (lf 3326211)) (node (node (lf 24740957921293) (lf 131955758268502) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 129749620490288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843421) (lf 3195235)) (node (node (lf 12147925139) (lf 1130512369127571492) (lf 12147925139) (lf 12147925139)) (lf 9224227824150015983770) (lf 68726792233005) (lf 1638467)) (node (node (lf 1368227) (lf 738665111048454152) (lf 1368227) (lf 1368227)) (lf 13490512007) (lf 140204310323383) (lf 1080976070419251216))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 882795691481890852) (lf 131403384971431) (lf 131403384971431)) (lf 122610110881943) (lf 3473693)) (node (node (lf 918828891447050372) (lf 1130511267736879112) (lf 918828891447050372) (lf 918828891447050372)) (lf 135801968320663) (lf 1843297) (lf 3441021)) (node (node (lf 118207768879239) (lf 1130522264866586662) (lf 118207768879239) (lf 118207768879239)) (lf 16980091053) (lf 1957999) (lf 17047249022)) (node (node (lf 100617059360903) (lf 639588118269378572) (lf 100617059360903) (lf 100617059360903)) (lf 15772262603) (lf 1024123) (lf 112160387203096))) (node (node (node (lf 4765048839) (lf 16107880534) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 7969876235535350530084) (lf 3691421747) (lf 3691421747)) (lf 14564384969) (lf 3391803)) (node (node (lf 1140973581) (lf 85221546786828) (lf 1140973581) (lf 1140973581)) (lf 4362543157) (lf 1925351) (lf 131952335257616)) (node (node (lf 1677893641) (lf 134150821412912) (lf 1677893641) (lf 1677893641)) (lf 11806208975238779568176) (lf 141303419363565) (lf 1144031966183538774)) (node (node (lf 3288637449) (lf 6051207674188580175886) (lf 3288637449) (lf 3288637449)) (lf 990904631520952460) (lf 9445872513899808129212) (lf 12885426204))) (node (node (node (lf 110511187370119) (lf 8265006131814288850990) (lf 110511187370119) (lf 110511187370119)) (node (lf 93089501971846011145191444) (lf 1153056755543883812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1827027) (lf 3227975)) (node (node (lf 79724123619464) (lf 882790748645785614) (lf 79724123619464) (lf 79724123619464)) (lf 94905178124558540946620442) (lf 1099008066820014244) (lf 117660831105052)) (node (node (lf 1269907) (lf 1130538759554515012) (lf 1269907) (lf 1269907)) (lf 1613893) (lf 139104664576181) (lf 13422952464)) (node (node (lf 8633859947400709554314) (lf 9076626824669780443150) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 184724396580880) (lf 141304359002337) (lf 1135030259721961500)))) (node (node (node (node (lf 1204359) (lf 112162266251316) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 9076536757075279380502) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16443285653) (lf 3178761)) (node (node (lf 42334217805837) (lf 9372081019704308629600) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 1153056756886061112) (lf 65424633258023) (lf 65424633258023)) (lf 2072797) (lf 3244399)) (node (node (lf 12147925125) (lf 1062939682415673380) (lf 12147925125) (lf 12147925125)) (lf 8389140541) (lf 132507057873069) (lf 15033720928)) (node (node (lf 3557138469) (lf 1153011673687425032) (lf 3557138469) (lf 3557138469)) (lf 8486466154191170060422) (lf 1144050111280234678) (lf 10200776728))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1098968476816900132) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804116066455) (lf 3391789)) (node (node (lf 1215980696489771014) (lf 137997836746760) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 9076626847213796245654) (lf 141302345474265) (lf 3359103)) (node (node (lf 819738705199775878) (lf 101165472088112) (lf 819738705199775878) (lf 819738705199775878)) (lf 8523358271) (lf 16175194347) (lf 918841537910636588)) (node (node (lf 1035923583015338118) (lf 738667310071709708) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1679437) (lf 2056435) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 9076689887159191650340) (lf 12282405043) (lf 12282405043)) (lf 15101272217) (lf 3375425)) (node (node (lf 44533509398543) (lf 891797947766325260) (lf 44533509398543) (lf 44533509398543)) (lf 532537) (lf 1990891) (lf 13087473688)) (node (node (lf 101715094462601) (lf 882806692436803640) (lf 101715094462601) (lf 101715094462601)) (lf 1153027620231151800) (lf 140753663541484) (lf 83572547584016)) (node (node (lf 466993) (lf 7305649321597894688782) (lf 466993) (lf 466993)) (lf 13624729743) (lf 14093884496544902398014) (lf 15033171996))) (node (node (node (lf 110511187435657) (lf 8265006135112823734324) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716973740197) (lf 1098969576328527910) (lf 101716973740197) (lf 101716973740197)) (lf 1728715) (lf 3178833)) (node (node (lf 1204243) (lf 747682760227078164) (lf 1204243) (lf 1204243)) (lf 1548443) (lf 16577781959) (lf 11544059948)) (node (node (lf 1946361873) (lf 134150821412944) (lf 1946361873) (lf 1946361873)) (lf 13758963909) (lf 16980549813) (lf 16107307024)) (node (node (lf 59926672416781) (lf 6051207677487115059220) (lf 59926672416781) (lf 59926672416781)) (lf 16309215443) (lf 141304358772929) (lf 105564659515436)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 7305658340891777351716) (lf 61026184060967) (lf 61026184060967)) (lf 1098997070428668052) (lf 3162383)) (node (node (lf 112711552835723) (lf 698140414741495816) (lf 112711552835723) (lf 112711552835723)) (lf 93696104730989123407855638) (lf 8523620447) (lf 3424633)) (node (node (lf 30238247673863) (lf 137999849750566) (lf 30238247673863) (lf 30238247673863)) (lf 4094009373) (lf 139104396091597) (lf 1966243)) (node (node (lf 810742502000967812) (lf 7969741112153366380552) (lf 810742502000967812) (lf 810742502000967812)) (lf 119310502109321) (lf 974937) (lf 1008889885857382424))) (node (node (node (lf 13221798021) (lf 1966280) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 7305739405685070168100) (lf 3288719405) (lf 3288719405)) (lf 9076798001593970114710) (lf 3375413)) (node (node (lf 9731956875) (lf 1130534357481406472) (lf 9731956875) (lf 9731956875)) (lf 3825655861) (lf 140752589668568) (lf 3473791)) (node (node (lf 963870385950048390) (lf 108862053597232) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953575607) (lf 132507192058031) (lf 1135002774548742190)) (node (node (lf 2617548809) (lf 747674509326467084) (lf 2617548809) (lf 2617548809)) (lf 59928551661581) (lf 14020088513050138345532) (lf 963880281621315608))) (node (node (node (lf 11208417415) (lf 8264925065921484406828) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 1107975676206120996) (lf 16308953267) (lf 16308953267)) (lf 778315) (lf 3547567)) (node (node (lf 5435957261) (lf 1071941932861472780) (lf 5435957261) (lf 5435957261)) (lf 106115288719513) (lf 1990819) (lf 1134996726496591896)) (node (node (lf 119307280490633) (lf 1130522266074546232) (lf 119307280490633) (lf 119307280490633)) (lf 565315) (lf 16443662547) (lf 131951059238928)) (node (node (lf 3154485291) (lf 9076536752677232869390) (lf 3154485291) (lf 3154485291)) (lf 122059348295822) (lf 141304358887647) (lf 918828887084204060))) (node (node (node (lf 900803498022609030) (lf 9371954894725486215220) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 134702859493557) (lf 8781623047872106397734) (lf 134702859493557) (lf 134702859493557)) (lf 1663131) (lf 3211609)) (node (node (lf 14161207443) (lf 1098963531162615828) (lf 14161207443) (lf 14161207443)) (lf 1564827) (lf 1925227) (lf 12080930868)) (node (node (lf 6509797393) (lf 1130533263338471512) (lf 6509797393) (lf 6509797393)) (lf 13758931077) (lf 8523800663) (lf 1080958478232944656)) (node (node (lf 90673421238059478307651596) (lf 738671708118220820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16443449555) (lf 141303419248833) (lf 16107536428))))))
set_option maxRecDepth 524288 in
private def p18329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12021f0c3e108e20f9230fc6a50c3d1a5e34e8696965f07dc1df8500965b057c595c03100f92ca62f984a709792c9e0db8b25818a01fa326c6b90c9a0bba1eac49507a902d60a580b496470d0c2fa8358964315742c9438586c20e1258fc21901752c760c78ac0884700c403c441f883e119c2114621828627fa05ac04b06c2109c1c48b030cde001c34e862101692c6e1c380b915f219ba21cc47708e210e258cc30304692c5e23b843887930d9c01d83c8962b0a141744511875a0f8a280c5010a212c4e2698b1189aa00921e4c3c907011a9e24989f48d1f1a9c34784c28c07180c034452b8a0614aa587c2ab03712c3606280f28cc707b418746038c06198a585c18f03712c2656a8a5c885f135c2a6442d885e10b42404b0788a22b92582c55d09d21382580c35f009a10ac57f8b01024d2c0e1b08389024a2c0614986708f7f053421387be95ff10ac1c44afd82b2014c03e42b989ee015c1cb42b7856e0bec15c4afb8092049257cc69d0c412bde007800b026d0a4e34c8626851f0a4c179828e95eb12a41c5843895e7123c25184b89583018c5604af1894a12f2564c4ad0a82178a09ec349159104ee09e801702752bbe0c68039033d2bb61d683de95d7123c22a84b895d316bc244809313da143c0ff8ae38d6218e634d8638834f13b40d34405880a120256ec0850151279e2ae857a938b123c25c49af868a0ac2479c4c5098e153231ec47307bd08ae11585b10c791e7e2ae879e8f171e2c47989af01ba279a4d6c4a90901166e2da85b30c09165e2cb84d10b352556232846907b91e6e24789f489831f8c3cd44bf8982119425f46538d860bbc32f865292370a7c35e864b8d42192a3cfc4f10bb616523cdc7b302ee1f5a0c2c79f031206140bf879a8307246c0c1817d0f2d246e3d581770f9d23ce06980cf1389227e04280aa913b05c4055478b81aa037c07389ac8d9f06440f380248d8b0d041aa469f818603ca335c3f30ac9186600c84e0870f0d841c34617831e13d4270461189ea01540db46038d4e18622f0c0e50ced177e33586a50c2d15862ce89548abf16744be43c783ca08d21e1c4e10b6e158424040b189c6153c2e1852701620f1c29483c30abe180c2ef840d0971157e2fb840d15b90f0e1e485c309c6153c304860106860c9c2da83c306120d54107855f031a00fc0d2455f864e0a0c10740b189c6153c2e1852701622b8a26ec335069d0f1635785ad041b184434f40e58d4a19aa058c0b10bbe16d42af84e30a9e170c2938529014a029c10583c5013e0f2c10680e5071f0ffc24040e58bbe05bc07284dd09be00941c784b780a2015c1ef438f8bc20e3c1d244b580b62b4a0a4c149113e050c44e4149829e052447940e5860a15ec208828901ca115c170860881cb152425b84e1003201e425a86cf11f2229c072814f0d891b3e07386ce896f006c1b48079074a1e2a058c55f0a9e138c2e185290a4e180425b80b108fe0f3c052820b08ae246a569c06307bd246e22a878b80fe178625a85e1120e075445344b59286074448840b18b86153c30084b7096a180c569832709c6029410583c5040e02c42bd83ff09020c043c58354816316dc058478b84f22ad4187845500fe1e2c48981d112891e2e2f0890903aa22a22f0c0e70f15157e2a784e30b86149c2af860109222b722afc4e30a9e170c29385290bb6157c236847f079e082c2f0859f12a6074448d45e1922a07444a3455f8bc2177c2da854f09c6170c294852715d20f141e58207041a12e4240830f0c12157c1aa82790af52ba6271854f0b86149c571c49515a10dce1af83728787170c2a783c3078e103456e85df0806120256ec60113eb129425c40b18abe1202056c5770b990036056800d016127ce24a8377079d27be2b9856d09c127b6190850f0b7d1f8e0c287bd82fe1e5a3cfc7e30f3e05f43de47e382ee060c3f145cf8932173a1aec5b30b9a173c2ae84e309c10d6e0c6803309d60a0c0d2408186ba0bc41ad407f8102002c03f46898d6e1a22314c6a10c5127ae27d8add13da27d44f58437055e16642d3855d13e527b627d85ab0b4a27bc4f68a8b886e2b8a544ca8b151216845494a8b8b56167c5454ae7831e0aa40dc4ae587e210f2571c2af15a92b8627b855d055a166256fc49507a12b762cf85a113d517ae2da85ea95b70d9c0c6803f00492b6624a848095af13b401f83808ccf1a1c3334ad58aba1662044c17101111a0634c868095a71244568c3ad079d2b3e00e813e959b13e40dc41bb831e06ea07dc0fb026d044e086811300492b2e24a841a959316d4256854b0bd12b1e0c784fb0375187634e861c8c8b0ca41ac46158c2a1912562c5b30b9d2b0e3538662958313ec0dc46378d5a18da33fc6630d4e19fa2f2c5b50bc92afe2b5831d0b792af632186a10d5d2aee30986b295731adc3544ab7864e0d52556c31b15592ad61708a9e956706440c9830e9563079410a4aaf82620592553c5af154d2ab62d7848d0ad616f2316c6ad0c592aae554834e8c831ab4320436d86d60db42404aa98d561962553c48d0b792a9608a816a8d7f1b0c1a7865d8c2a197231ec5d90d7e1a6c31e463b8d7218ea551c0fb00492a861f8841c8d571ab435546b78d721ada54fc32506a92a7619582108c631adc35c86568c27184c31843af875e0f3254dc3b307b9) (ReplayFast.packedGroup 6 0x1ab60938687158e275c57442b9838e283215bcae7024d0a66030805705721a345198161056e20843568a0f14920a6450d4a3380ae28cc34681270d42275c5118ae9838e28d2573c0d50edd2b5e0b0870d8d5a286c0e38a2c81330eec04c861d0cca0dca004c0b70e1a2be40044acd8cf619924ebc4b1107913a64eb804d084e0e1433886810962112a1c0c38109d21072564ca211485223e213888e93ef26cc0b989f6911b283c51f888d14852b1e5058a1f144622362588427111929862728b42935716ac5304913824e26ac078876e82732434487848080c304e4029891300c129465288a3e8f13287c0e38a30827304e40308035006205645a78a5b083504e6030800f00a604e40298a330d1a049c030802f02b201c434d86a113561e2234dc15702b21a6c521406195fa0182519c4f3072d01865198053024e018403d807d019a055c4ea8a43147e2b0602584b1157f0e1c553c5e107dd1e26258878880c328cc0298061154e055c03e4aa7948629862cf8a4894bf0eec1b94a5d89ca0e0252dc46f08ee0f7a528c1d7146129062ff80809357035406f89aa9467014c0938afd0d5a1a341f0868709ea06dc2a289ed1443075c51a49ed8962224235ccb4f06ce009404e83b507020f7c274846f08391ab60e481d714311a864fa84a512211a7627a81b68d3707245114693870e19bc33d83ef095e1172348c5a114711a3627d83968d17035407389d28d0f27d42528b348c470e6c311468586422ba2058c50301611a0e1b38b0486c30d8457f45c18b5e27b2056c5b301590dc62d785c082eb05b40ba435f86be0dc22eac5b10ba9175e2d885d68cbf16bc55f45bd8b5e16f22dfc5af0b7d17662d885d88c67197c31944638d1a118a32ac68d0d15183e32a860e8c37195430d460d8d0e183233ac69b0ce9190e35086428c9f1ab4327460b8d5a182a323c6b90c8d19ee34e867a89871a4c26146518d22130a231c68508c5193e341846285df1944177460b8c9e0bba004c60b0011183630680088c1f183c0044a13889a2bca15cc3690571069e0c681a68c23063c308466b8b6e19aa4ffc5b51591276602783868b9f16cc2e749b786822ada4c7c05f15cd04060b781008acb16dc2b241ef832207ba2f1c5b50bc5179e2da85e68bd316d42f441b7831e06da0dac18f036906960c681a4834306340d041a3831a068a0d9c18f0365142e2dc850a8b9b16cc2e645cb8b66172a2e4c5b30b910e5e1b48396833f06340cf45d18b661742313c323154d0e061b383808867017c566406189ee0182215c063158d0abe1b38ad683730c0c17e82b2824f189c2158a510372013c510818f009627644c7812700a610cc1578079017e03140db81b309a604cc01242af855e10ac219898f006a113c1d044338c4e10ac52881b9009e2884093813b055210ca157c627085629440dc804f1442263c0938053055e29041548af700f9189e2158a510372013c5108127131e055c219c2af148110ae4c781270c4e10ac52d82790866297c2d08a4100a6055c03e8913801e04e2313c98f073a296c215c1270b56167c2d28a4114be297410bc43715c1049e0938a41131e284c313804d08562942109c21305ea085a488c46907c5189e0dc898f024e2904215c6270856296a313c127167d188e01a836909d20e04209840307c918862a28554824f263c58180551426244452d86230372049c1ce86208c47263c4888a5b02c22c0c02a818f142601340248a5113b213ec1ce8b26824f263c4888a5b02c22c0c02a818f142606e41b484fb15820e740db8295165601f403f839704322c944ff802f019a10944ec80f9136e049c04186270c4602e2488c98f16062ccc5a046998c4e188e34c86228c43263c5958620885709e459b4411805a0dd213cc39d06d210c415c41b994662d4c52f8b0908222d44520898f0b3a29745308053085605044898911031e0aa417382e5036606e41a8835304f213d45a54b5396a229044c78b3316112d4616c842a855f16ac1578a5a882310ac509862114661044584c1c7144110464c78b0914822ccc52f859d0b3e29742088a5a961316ac5848a5a969f119459ac46907bd0f2627283c8846301540c7861109ea08bc1188b4e8857263c2158a5b0b56167c5208a5f16062cce02a8ad488572c0c4c7842b00aa2ccc5208ad516692cce2158b098b4e2cca157c5a114be13e421a82af16112d3e0dc8b4d854a0c3a5a4c17301312d0e1d683d0885710ac581cb031441176e27885da9607071c519442b9692263c02a8ad514be2d0c4c78b4900aa2b5452f89ff14a22d3450980f908562c0a5a6c98f00aa2b5452f859d14ba05840c7891312220aa40d981b905ca0b9c27a832504f20d045a5c30f045a0f82580c0f916012b360c782af15992d2652081d7146510fe23b843e968f0aa409d4b45831e0aac27c81b49687167c52d4b0f875a0f7256ac18f161d0e261b08388882b13e41558ad4880b105420245db8bb6164a4c7c98f14652c262d38b089673063c59c4b418b3e297a063c0c700490e262138388967f16ac5204b3d831e0aac5604b3b831e0abc560437586be0dd259acb3514bd2ce61548ac0966f168452f4b0f89f22c3a4c7c1d9131d2cd62ce8b3388222972595c15d16551006200848096630f64240406186d2018421b83968d4b125420e43e5875a)) (q (ReplayFast.packedGroup 6 0x93c2c081ab053a192c35e879293bf2ad44eec11505f60a324ecc1150519275e24789d188ae27d24e7c4a5091e12f210dc21b053926ce2908ac493631f4441581790f5926b619e880693571aec355865e92270a441818210921f022c0ba490d8b5a083435e48e786820d623e2c34104751f0e2c285d68f270cec3c8c5810bad128e251844d09751e26019807c8d4313ac0d0469d89c615ec26b85268d370cfc16d8a9e8d2f00f40cf4691867e0b7c1ab45df8bbe0e12345c059154506ee02d81ba85d3016c174468789da00fc0d146838072068a143c03d09d60a1c0d24677867e2ad20f7c1ef061d19be1eb8b308c3f0a040d2461189f606da2d3c5df00d10dd60b083748ac713ac0d2453386562ac2283c115154113fe095810089730fc44d6443388de12e2214c3f50201102e27681a488030c9c1aa82fd04290fee019819e871312a42884375873a01f2177cad1075a11941ee41bb846613d40dd42e984661a7214cc3fb0ac604020afc40b0801000e00180098d16049a003c04d0711000e003800300120a6447388e502be275459989df0b3a277417489e082bf000c004815e8533000c004829913b605844ea815f82be0f82149c2df06a90026149800700aa13ec0018009073a276c21489cf029606dc1ba854513a60bbc3e2437593b6052c09384b10d420dd43e14429967227aa149c00700aa13ec00481b700ee000c1ce89db0526273c219854513a61e4c177c42903ae0bbc4ef4433824e276c25886a10f220dd621489df0b560bbe56a89d48527055c4f540878a0e021a12fc3bb140107b631c82ee81f32b0c1b940d589f206da05cc25f0cd502d60f684e0816311bc23b83e28007049c00380b101f2012c02a8009016a0e7c14984f50c222c2c10c82a9070e0354025866d0cde2b0c57c80bb0172000c50840b5824e035405880f90096001c05a8a35070e19bc57c8375043208843088a6486eb02ec50a811d82ae2d1a05ac12701aa2b0407c40b18012001c02a80f9016a0e7c09380d500960e0c1c3866f0cf60dd408e81d707da292451e8a4b077216745228a4701620f821bac04b070e19bc57c80d509f22c7c0db411d8d2228b205ac12701aa04744d584f9086606dc10c85ab016a283a08ec04b0706063c1d08a43146a16842d38a6914ce29ac1c384f90d06047433784ff14ca1a5c1ba450988ea11fc1ef4375844214ca149c38307c103e60038009052603e4343836f06ea243448783a114a205845998a570b3a295452c82e987c208c413fc27f06a60ba21f7c509010f021c0f74375824e035c003805500120e7427d81d714862ce45998a15163a06dc53482a70432167405d8a6714d6187c33b83ed076e0ee453180b109c6170c11d81ed03ca14b214cc00900ee26ca07cc007053203e42cf8b3314ad0a66093829301ae001c25883ef0cee187c02a84fb036e08642d5859f01760a6459c8b33142d0a664d58b3b141d02ee02480ba85270a4c5188009073a28d2149c0070b56167c5168b331471048e15c83bb13ed01862d58a2c800f0184003812700120354091804b070e19b43378ac315f219ec1f784b114460e7c1ba8a1c8247001c09389d90cde2be406a804b0246087405d41238012001c09389d90cde2be43368ac301aa012c0918a35073e0dd45174123800e049c4ec866f0cf6035425883ee800f002409380d5000e286450f89ed09620e741f786770c3e048c2cf85a5053228a45138a2b0092047405d82211449001e00480070f120e745744007800e0a4c09384b10882071c2cf85a5141a28e451b89d714750a4e3868789038e167c2d28a3915c228da003c12701aa0a4c02583870cde19ec4d8869b000d0a4e149800913a227b2149c70d02c22744574415f8b42169c4ef89dd023a2782091c913144503e62d58a3e816f0ee41b94007809605040038a231416057c0b0838713f2286c33880f905260b2c09140078282012c4ec866f0ce22be4149800702be058406a80b7039227f405d80f9144102de0e48a0e800f050450a80d5016e02ec0038a218356048a500c37313ef2b341f64375816e000e001837493db287c1ce8a228d0f27b41ce868693db294c1cd8a4e93af052c08e86a10f6527460048077024e03544d9c12709621ab43ba49b1824e0fbc2588126922716ac50d488f805a035404183bb169122361a3830e8d730a1420c46ad894a2baa349c48f08351a1e1cf8a4c8533282c511859f0b4a28a45708a268013002402a82990d0d176e03e802f01e115760878100857300ac52f411d8aba176a04cc83b02422082004c00900c327440e389d28013049c03080090572012414c807f019a1e243d68143029602643498a22813301244ec866d0cde2b0c57c80b70176000c10e89fb146a103c1ba8a2e80130a64030812700ae01fc03e80cd004e00d40178031013201243d6883b0e1e04740048083028626c204cca11136627dc04180988d0f01f401780f100fd0ade2a283e085330adc14c8ad700aa0f8427a81b70a8a20fa274c545036d0ade14c814100c2049c15b89cf09d2276a15bc6ad00c20a6402a82b712262234599815d031e00bc0a0812707c2296c34384f50c222c2c2a28295054a27b408086b913ae223c5008a691602293a4ebc9d714a522360938687111a275c51049ed93da2852356c29900c21ab215cc2b91415) (ReplayFast.packedGroup 6 0x11b423f851b006a0f4c17b8309042a237c39a803503a2242c1df855510cd237e28d82f70612085423f816f08da05c456d803d07a62bc44b588df11fa0efc0fb87df82e61f7a578c17102de2b6c28d8033004e2bc40ec889895e32bc41df8ae995d22cba578c1d911592ba634a866706e52b060e788ba8e6b1cd456088dc8e6b07cc0fb89168a370bdc184821508fe11b428d894b119e2ba41e8890703f21cd41de894295d30bdc18482150e6d2b8623a896786d20f7a39bc16f02e21cda28dc51b05ee0c2410a8ae108fe11b41e889671197071c465496782de05c40fb873512ce0ef456d8929037a049a39bc1a3031a132c012473582de05c439a87370049259e4b383bd0772234a4b3c8d9077e259a573c1d1038e240a28dc2f706120854570816f02e224c428d8025031a2b9a28dc2f70612085457089310a362b9e0de891695c311fc0b7846d02e2063c012836709960f4c57088dd15ce068c48b4ae786ce25a40f98737077625d2570c46d08fe0d9c1e981d109960d9c57081f70e6e0efc0d1890a95c3068c4644ac183ea232228dc4cb034502b624b832d015914560c48ac0875f145428d84e08723147c24c83f1089e0ddc1c88419075e27ba327c49f0b6205b4243864e95af07ac11d4acd8a32144c270439187220e8221fc4a9087e0f9a563c49f106d2b060bf87ce957b030c1ca83e095570bd4558423d862609045554239847a0bf411c4ab1818a151411d4aab83be07fa54fc51f079929ae09781688d47124c3514a6384920d3a403c493100d295629781a9068208da0dac4f90369293e242865e8d0b1aec35589ec8487077c121868493630fe408049ad86522b12421c32505c20d5a420c05b036520ee04b81fe90732c741f0482b868617c41ab48218632065c1698274902b0d0455a48078bfa2b12217c4d1085d194e2d88581049e194c2eb47f9835e0b923c8c3c50c4d185627381a08133026430a82d90f59185641f89b11056185452b883c8c2b026441f8791108226c44158485057a02042fa8843093e0b4c40a8325149e1aec35589ac893709a40ba409994aa1abc32186a90d6e02644d8882b0f22210441f8615093620f441c85f51086127c3fc87ad100e1e4c410833f06420d5455a82f3102a065c2b5827105d6175c2be857f056a04c441d4a55907e26c441580990ff21e4442086150f5a126c41e8807090a197c40a8325135b26b43e8483981321fe44d8882b0f22210430a87ad107e126c41e8081100f121419082e105be2054410824f032e15ac32f84bd957a09c224dc7ad0ff20c842ff8a4105c20b7c40a8821049e065c2b582710c7e190c35b86af14c620e42488807097a210c24d87928c2b20fc4d8882b0c2a29ac520883c94a7298c55d8174900f1244594461581321fe43c88841136220ac30a882105b6294c40a86430ad61abc31387d08c2b26c4415883f156202643fc879110820c845608615102a0c9440385ff153d201e4738807035608fc52a4615955615ac1278614958315f42c185811076210c25583430bea179a529c32105b6294c40a8aab0ad609d2558c449088e20f441d85ff0947123c2514aab820e1f42551c2ed04e1294e16d8a529543093c16182708f2302643fc8791063e1f423c8c9b110562a843c84a65834213ac27385d08f231e444d8882b0652173c28f883e8f2326c441c8791107a20ac2fe849315e11e463e88a650d7626c4415832902f61eb4551880715421a44410833906b20d0c421849f0f212a8e19488e70be20a4c4218a4d104129964d8882b14ca2a862fd883e94cb26c4415832914ca299e24b85cc94cb02643fc89b110560ca404086410ace29943d68a6709262a7e535883c94cf02643fc89b110560ca4533883d0ace19044d8882b01321fe40408a650f5a29ae0bd87d094cf159c320862d065217f43e88097091605d40408a650f5a041c056881494cb0af434882e110422054127819704e1298e287848906e1170624485c094a30eb41e649b1936229424e8c545018a0f8a4d8c48f13a20d344d84a53832e2052351c5f915e1026604c834d14a626c230ac2730b5a18543514a3d876a28f252fc11502c529660d789ae94a7275c04c8a51907a06043e8451d8b12163c28bc51d0a2e1382508c07101e926ce2508a10889b0b3c26e409994a2210c41583270fa2026441e817b0f5a0a4c410833b093e121c2c085d70d761aac41f89ad05c2113440a8807155a239c2fd8840935b02041aa85fb05f6210432f8a530c4d113619d82bd05c2278440a4293867e0a4a04cc82b064e026442089b3107d02664158099148220fa04cc83f057a20ac3e88a51108629643d6848d06460c9c2ff8a0106b212fc40389ad067e20842c081ab14be0a8c226809894bf192432586ab0d7a16fc2ea850d0a5e154a52cc83f14af17fc22b84be94ab2a545a28a7a94a7159c4ec881494a320ac1938b23107d293e34d87931041293624f879294970cbc4d94a458142026c0124a3d817e0222519caab0b7928a61a78aa90b7d289608d81649417093c18e8a0a9367124c4d94a21836a10ac2a483e0943f13d40da4a1d8a860d2411b805b0475286e24989d0942f06bc0608234936717e44d94a118afe175a507c6a90cbd282e13986430d5e16f2500c32711cd27f61f8843a93db189c08a8567051927ae0d5829c93c3))) (q (q (ReplayFast.packedGroup 6 0x11b423f83cd000a23741b0825f11750d8618482f702e200bc10880ae84bf053448b81cf129507ce10881a48353252c0a68917000a237418482f7042206940748ac0834b11fc2368171001a02a401d83cc829b001446e847f02de11b40b88039029a24c40d28adb079a22744a581f301d206a20f9c00511ba05c401c847f02de06940c68ae1004906960d2847f08ea0f7c4a58051117605340e289308353071445d41a580ae22ec0d4814d88fe11d425a800511ba00e40c6847f02de11d40b8802506d20f7c00288dd02e200e423f816f031a00941b4847505d20f72002c08b000a23c40f9814d034a22ea0f9c93100b6009a0a6c00511e2022c0a6400588fe022c0f988bb08ea02cc1ef8057000907ce059847f011611d40d48ad3004d06a649881a5838a252a0a6c0510009048e24683230b7d038e0bc86d281c3018c30840d98c72196a069c1cb03b22472041c0270106226c02d80cf9146071c4534083804e033c45888a700c6228c10e82ff01660c2411a8082819f0e0c0598508810702cc02680eb0ecd0136013804d119e036406788a700a223aa026c0e301ba034c44c80511189009e0a681a5004e013404181d712b62b541ad897b0b3a25da041c02703e60132013c437034a009c27a81b7043201341d380e10a5e05340c784270352048c4b183610096020a091c17102de06940c78123004a013401382e9074e038423f846d029a109c1e783bb01e21b32091c04d034a05340c78427074e0384091825e886f01340d2814d031e109c01382e9074e05bc0b88369004a00cc018825f0572199430e81d111ca223c47a425f8066097a1d3c04d034a009c174814d031e11fc0b7847502e22324019837992ce0092013c14d034a063c026816f02e2009c1bc8369004a00cc0f9c1d1024d009e0a681a5031e11fc0b7847502e2009c01981f2804f01340a681a5004e11fc236818f084e0f3c18482f705fe083c1bc86110476232412f80c50e69097e0e8890a83e700940e1c36907b9009e0f88139004e07ca09cc0330e6d009e0c78427038605bc0b883a702720da401280271192038412f41f391b207cc09341c38386234a09cc47f08ea11b423d88d703e604e20d2c1a515ce0132213c16f02e20d9c01a8024838707cc48541a5884e05c40b78adb08fe11b41e7814d009a0014465817102de0634019802515b6139c3be8923006611b423d81c306b6069414084208387070c4ab44279252071c02643a787060de21b0c96b11de0ba4491408381062c6a0a6c04d03b201340a688ad11320d8445a437988fe11d41ee436185720eec07089f6829b01340b7817115b6036e0e888a0809b036c02685ab126d013606d88cf02de05c4026814d0b3e254c1b08901086e0e9c599815d123a23e40b98379004a0da43778427127d0de60c68378874f036c0a68099119e01342cf895306c211040b78171114e05941d38025099a23da1d3c36706d20e9a21bc8cf009a036c2cf895306c2110423a847b08760e2c04c4361828205bc0ab82ad114e04fc01480d9084a10dc49f80470bbe01a20a6c0db06c2247456a814c809b036c0b7804d026e0ab40a6404d81b605bc0b8804d0b4e0d9c2958025031e24722d3c44108da11ec20d816f08da11ec35c81188a5705bc0b88adb06f30704483404d81b6233c026891d06c307040e589070066229a026c04d166605362cf8952809b013449f844108ea11ec453866915aa10f41d5868c809b009c480844108ea11ec1c18427000e013421d866d0ce62b0c30d8361114e05343df879d00d20e9c1bc80910f810d8601a80311276104447c40db919e251c3ef80db127e14ac4538035006624ec48381d3038224dc48e894302c22ccc15c88fd12a6198448080e5009a0d82295c02703aa076c0e58047120e24dc48e803d15aa23e44a9852b0282056c48080d90b4e0d82295c047004e036447e890106c205142d340db8fbe009c467852b114e075406d8907007a23e2295c7fb0fbe251c002847f06120bdc23a82ff08da00d4019839d041e241c0e981c1126e24740b084fb00fe06dc5928ab107c60f3c29540db82de05c40ea81db0396241c49b891d15b62ce447d893b120205144a182b901b6180a3fdc00509ce138c3fd48fb808e0114021893f123a2ce448047fb920e253c0e981d5038224dc453891d16661fea47bc1db03aa24dc30f89068fbf05bc0b887df004a06340c788df920e070448e47fb8b3a254a3efc943119e11fc236836712760f3c3bec3bb0e21146e0b78171162513a6267852c800b146c2748005127600d44538669807e0dce0ea8906800b13a4467894b0a360efc3be81f9120e00f447c8033114e009c1b986650cd2187430d87df01b201a40028b488fbf00f447c8033029e229a3bec46d08fe0dbc1e984e9119e252c17b8309042a0efc3fd473581c20eec3be44e989d20bdc18482150a36237c4b481d9117600cc01888fb0e6a11b423f83d311ba25d41dd87de91bf00fc01a8ac1122d13a617b8309042a146c46f81d915ee07dc23f846d09d20f4445a83bd01c22bca274caf715e211b423f803507a600c401981f7077e1f7c47a8867037a23dc27a84e895ef226401988c895e703d43be4af183a22bc401f803511412bc64568033121523f61548af691bf237c47e81d103b2228247ec8df11fa23260e888c891fb) (ReplayFast.packedGroup 6 0x6cc30d805f02c5283e0b687d690eb21d450749e1906205f43eb46839552137215fc2bf067a2782132c2fb0d0507b60b6826503da05d2561c1cb14f5256e350861515de069c34b895a95831a8430a85ca81931adc2d888ad019101961ca806490eb0c74230c6b710ea11843c943c389ee0f0a55fc30102892aee0ef83190c150dc618e837084e70b041394a5987e22962293c4e70a4d220600f8019019521de290896b0b9509b6440826d10ed220616882c311012a8e1278270922311944884a678b6e09841874a61892e2b12307c5210bf6183a43ac24f10e92966228841c821304840844a2184ba0ad248dc32706b121d62d88581019115a62b484c284db0b1c43a41ed84da099c0f681fa84cb0c64132462f8ace299a307c497135909a613481fa84cb18ac317864d0c720bb413281fa82130cec2c2891b07cd041608281090c1d27de3548aac93472ab44bdcab9136525de09884a9160d00c6018811892eb13142bd440b807e102a4b5c2150422158e01c8562912b00e401b8288910b22544428886912b16042c1889492d30d041b94967862607f24b1c38d0749256e24a83d308ee10824abc92900660a2241cc5450a21135e41c8238899f135c267859892a7113c1f8894b86ee2b2a0cec19d051d251e0c8818f046d24fe063893e92530a2449481a292872b8c10046638b72198a49fc23915ae06bc012465b8b6e196a49dc03700720a3a49bc4990a3e2d0a498c3f909010a2e0c68193051524b655c88ce8d0724a4341828892530a24275828c8efb0c840ff8ae306e118ee14584e70ef908a624b851f0ba104de19e863b0451016602c813681930ce435b864701921932485c3431215248e0ef81fa90870d0c2fa884291a7234c0fd4917867a216248ac47908d6106a485c5f50c4515d62ba81cb03aa2862469c19511a5240e0968a5884f70c0c13d8210920316042d648fd935229ec0df8a3a91df0cac13b88ee8aeb26340e089988a4b0cac2ba85250b9523ee2fd8080815b17ec05646ef8a2e1bbc27048f78c02020247ac1d1132d22162bf888491e3268c0e389a891df081418748eb8d521adc1f348e5805e01e2455c8df03ae22aa46fc8a903b624e246ec1ab059629c246cc38b09520f7246bc303041d1a36254868c91a7040c14448cf867a26ca465c5410ab1232618182889177287c45d48c589120ef42df443f80be10fa45dc42b10820f8245ac3170b7922c62a085ea915b11842eb47e1862a0c4c3f040c981921752453c52304251a36346843a86db0b7412b843686bb0db41ae488f892e0cb444748a3868e188e2a08622914312b4288489d8a3e173a44dc5ed01592266196851f0932223e2bb85d090570e2c1f0429783261b32114c2970451089e323863b03560b141134623895a17a2111c6230835032617682230539031e06480c6900f114c0b447fb8332044414747df832a0a223e1c84114411f0655d8626844f27ac17682268c33125430c47bf86ee0f523cec335101515961638826816b0c0c17a83090169096e12d85648efb0a2c146803d03451cd6244848d0fcd1bbe1d9850a8d9b096401245df8b1e177a35cc49507991a3623b83dc8cd308dc334823a8ce70ddc1d2466d89ee16620d2c46d08fe06941e840b5956602d418743338666209a330c3350cc119a602d8b0a8a3b150425683470a3a17aa330c33310d9196e12d830e89931324262859883870dac0e1461d835629ea30dc055036518661bb83cc8c230664109460384ee0c3a140c2810425177e2c484e0847b18e411e45378a6e14f427045a789520f8a295c5390a7e138206bc0d7157d0e9e1d683a687cf0cec1f3451b865220aa284c329100d069e01f81a6896b2a8c0fd44a1855e0f241074437865a04542bb828c87cf12843e143a794c20f3a14bc6b70bb2175423082970c990dce2fd864485470d242a185e485430a8c17582a0828b12541d684b8810705bc0b88082807700ec057413980a210da00dc01b0c31036e0c087968107063401c802480d30ea404c406388ea0bfc182847b0aca170c2f34005800a00a603480d301060534013806300d2020c0a6802701a6016c014408383b20dca014c06908fe11d401483e680d304e404188a7029a036a014c0d309ea0e9c4c781d9074e240449f88fb03aa241c1c384e7029a19cc013804d119e186c005802900d223dc0a288f8874f076c0ec8936829b00e40a64361807a107a12fc25f03960754481425f91460704450413986c204e20a6c4e70416068a09cc027005e04e40b78171029a0e9c012414d85fe053417b835508fe11d41b484b504be1b1a25bc0770131097e21b83de829b05341b0825f0132063c0b7817100ee01d428d802516160b7c36384b58e1605f4373425f84be05340b0815d08da11ec20d839b0131097e1b0816f02e212d456d825e896b05340b083a101310de61bc8914886f03a40134139841604e20c1c1830ead05360a6800b005e009a213c4c10ead0de60e0892c829b0d840a68079004e03a412f847f02de11d40b8818f06f10e9e0c7825e86c311fc23a84b684bf2b9c46f414d88fe11d427381a3041605320d4c943038e24a20a6c4b7004d02ae18482f702e202ac00680390421001623f847503520f7c00288dd04be00ec1b3814d122e0d8449881bd12950d860b78171031e018c012425f829a)) (q (ReplayFast.packedGroup 6 0x2a4419282db06a203d407980c5018602fc4208087014a02841f784b103760f2c0d48a45040e066c4ce42078aaa081c1eb8a7f08f22c0a1f7c08702be0b6c54880f3018a210407a8351064a00ec07784af0376028405f80c307de0f6c04c83a9074a0d9c522844f02760ff42ae419b8336299c29b43ef8aaa14341058207000a264432d83d70b2e117427e851707b30d9c1b483a487af196c25481c314fe145c1c9899a83771b8c0bd86d2810f057c16d8a9101e6031442080bf018603d41a883250076021c2aa83ef037609dc34380390e6e0c3c057846b14a106ee12f81ba810f143404380050377237c0dd87a3047e1e920ddc17b0f8e08fc3e4415f82be176c07784af037618121e5c6e702f61b5a1c7c7dd02f61ee20ddca9115fe0314464415f82be00ec54880f30376036a145c33d0df9088e2548af282bf2a4407a80f3017e057c447851f0b8624ec057415f82be03bc52e415f95220c9457f80bf0aaa1434002815f01ea0d5417d8301112a24a431d82230796101c337415f82be01a2112c2ff157d087610e89e313e2087c4f4421d843a089453a4265890a121c37a415f8aaa14340028aff007603bc257815f04ca0f5c1b486050b360cb42e185c50cde12e414583f307fa11744b18acc84cb057c2aa8a9115fe02fc061803b01de12bc302832d0a3e170c31d89551386117425483f103860e3c08b829682bf1554286800515222bfc05f80c3007612bc19285fb09fe0f5c1ec832506aa0994180815e84cb0c9407a826506a913fe4e184ff1156117227fc99b12aa1b344e1845d09520fc40a28a9b09fe14b40128579022e0e3a583c20312252c163e683e70fb92c0640f83e7106d2be657c870695ff03cc5484ae1802a002c057403b895e03bc5708605113212bc0778ae10c0a2b7c54880f501e6021408a85770bb600ec20f44038216100a57bc70b03021b9a4cec99d0ae92b861708aa515bf116404c4ad1893e12744294a9188122a44170876c95231db44cc869b022a017c202443b895210ea377c015001602a22d3c4fb09c10e5e2d3839683d313840f486ee871f0e3c210499d824e06f40e7899c8a3b063428e41bb8d3606ec2024a5d895e18124e1c3a9074a103c206836706f60a5c14648df8aea09f445481cb123d15c62b888de933711cc23e83dc836306c42c94999864a1b12464c69b10821012455c4a903851fee0d589c28d9b003c12c810f125119ae1fa855c89fb0e3427e45db8a42223a2b8c1d911551016202899884f70cac0cc87fb04f60a2228ec191042113a6273852c89cb2b843b24409895e13043ab817b0eb109ee195827a880b07640e381d71335100e1fa84e8871f0abc147409181221f1a111c895015d03be2a084ad16020e3c1f080ef0446155407980f100ae09e40a685db165a2bfc2f54223873a03ca077c541095a2c041c783e308fe11a423b83e10bea16d4201855501de045406d40ef8446106c1e480ee880717d4580838f15be03ca1c7cb01017e030c2568541038616d433585550a1a00141c783ad092a05141ee8481072e14741fa84d507ff028c012438f960215042aa850d000a19ac20180c50f8602fc06184ad038617b42fa80db022a11441ff80e900e2058452e838f08090ffe20185410bea2c0406285ed018602fc3e1866b0aaa143400280db08a2045425681c30b6a03d41e4814d080a0cac050820714fe0bec2ee82910ae210241ff866f09fa2bdc3838516880b13941cb83dd153611dc234852d0af210821c7c32b071e1014464820e880b16d40c686cd080a177427e438f895a16d41eb8397071e13dc548828c8abb09642ae466b8bea100c22c80da8807100c04c451d892a0514568866f072e0dfc1fa8b1089ff133426d852c89d3096427f44e5898a13a2201c541160203143e180bf018612b40e185ed08060f7454d847708fe0eb41d4807701d201cc2aa84e50a3a19ac26a84fd004a1634581c259021e04ec0804403960217d42018adf80ee036a335c5f5065614741738405041e0c0c367810f051110160c6866b0ae2145a201c3d7160202fc06184ad0a82070c2da83ab06ee0dec56f850d000a101420180f5029a02bc195820705220bec53f466b8a1a00142da818d0d9a145c17d85dd0cd52b7e2a0855488272b7c0c084430fa9100e20984030cdd2c062fa876c95ff0bec17881610511088e111841c8fd3121424384830fd11f0e02d87c2871f10241c7451d8656147257cc1810dc51f0e25687c301aa0d1c2f5482d905a06043e94af783021f24122857492270cac4894af3962e0f7206dc0db0f5605ec3e74a6789be00e405780250656080c53340db830e036a366c32b040a0664366451d8b6a0d1c559851c95e30b5c5784a238fea2bca301c603134b024c04787d28c071dc404b875884fb09f4301488d8b6a095c4464991932207040ea899e932326440e58a229333269453881db133126960e581c913491db628a876d03021d62272c555074213942964a7f95661b36366830e843b088410e8a7e95230bec2f54225844a2a42579c805047e1fda578c2cb103d2b862e0877893d70ce44f54adf888620ba3fac24504921fd256dc3ad014a2b7a35fc3370d7e26ca569c33710b12b2e57783d495530b7c0404881849e2aea065c4eb0af5006e440801b09c101e601980788037006c01080ca80bf) (q (ReplayFast.packedGroup 6 0x884526421f8c1e004a0e9c70d03a2074c10f41c9818a08e2009c36906ce026401084ed002500861c681c8802708b403f836900260d9c01080a905dd08b61e5840d0e9901e61168078879710641b4838d0e360d9c27683ca88330e3420c440d80fe136426585590aaa17ec29643d9861611e21c6c07f02990a1e55c85c080ff1c8c03f871b050e0a2e2ff89ce850f01fc38d82870f35087e0e08a7080ff01fc20640cb867a0cec39e407f8796087c1c687230a8a01fc275849f0a5e0a2c36086550966026422080ca85170a2c2ec407f879601fc1ec809889db01dc1d2407f843e01fa275c72300f61cba274ca3b09cf071c515421f86d60d9c35c87230a46143410f807b0e5e1ca427386bb0d5612142df83210df1139e24f87230a5e176419e85450df9138e2f8864487b301dc1ec4287850e116c04c4287850e1b9a248c7470b02160c3a7447980560842235c07701e510c624f872e88331c6c206c6e702fe1b1a1f6c0ef0c450f1e2f688a2878717b41dcc32f0a42298203dc36906d612b403d438d890e120c3764381865e14842e54375832e0924516421f8932087a140c28108010d6e16581ab14f90c1e51b8a27038a264a180c2e101010b6e18b8a32857301dc0b542a784ae0b6c19f82b0850f1c2c0bc86d684431a2425940cb86d20d9c065421f86d60d9c54f41f1892227d20ebc341078d072e2a0859483930f2c38d41c3864e2c8a0d1c4ab0901053625281c2819701dc1d1407f8d8e0fa4388407b8a820f7203cc2a71699017627185c313cd00f61c0841a805b0744016403981020d541948600805b074c543402b8056102c343803f05f20c1c0168039073e103420782af051a058403e807f00a202940784039805619bc01c84f700b900e601c863b0b8a00e6016802b09da11ac23c835b007900b6016807909d200ac205802d031a13b42d38038805b00ac2058571050601e401688b280f30e0c2dc802b06ce16dc27688b50f2a00ac01c840a80bb13c44cd403d807a107201cc06706160c34180857103b2237a015c18d007201742d384eb163a00ac03381d912a215c4155856080bb00ac0e5861e805700ac01cc03912820174474899a80bb071c493402b831a00ac02e88bd09ce169c3ca405d8d9a0da40a685b7031a0a1c02e85a50b3e261c4c4852703ae13dc28b405d86d216e423e830d08e611ac0c6897f1302139c2ce83c3130900ae015805d00660c041838079163a01ec05bc057073a09e403e8afd02c20ad203dc18d00f2194c2d3407980660da42dc85b7031a01e427984e109d601ec49a80b70b4a24ba05bc05708d611e41ce8b2d084101ee02b81c70392254449c85a506ea252203cc933038e253202ec02b06d216e42db818d117e13cc27084eb005b23042ce85a5118610c445c402b805622a403d802b115e0ee4297850d029a0c2c180821f0aaa21cc0f882370ae2017456a80cb112a230a015c07b0a5e14340a68033016e15540d183b90056222c1ce81f100f200b446d84eb0b4a23820f8c52f06160c0411d80e110e608842cd41a38a5e0c2c18081a300f208ec07081c71249068e286830b05f2085446a83bd03ee219a05bc07b029a02dc275852f0a1a11ac23c893d0aaa0ee4445839d083102de03d852f0a1a0da40a685b90b6e0634270893d0aaa0ee41c6888a805b00e40c683ed0066068c0f8847306d2063423585b908fa0c341e1805700f60ee428086950cce0ae405b88e3005a167c45588c7073a2cb210fc219043e038445244e983b225021f6c5a10e9501ee01c897100f600e44b883690b7211f4186847308d6063427583c301961e3a0ebc5b90b6613a203dc9790b3a16944be843112e500e601c807b12f225140ec81d7038e22dc4ae892b1666157a03dc94503b2075c45b835b12b901e6074889e807324544648039077601e201cc91511920e0c31e80390572199433d80df07d901e61c1847d08e60f7c01cc38305d2233401c807b123e07640eb88a500f2248203dc0390706072c0e381c9115224e403cc05101d201ec03c48cd91a2071c466459b8b3623b2474c47d08e623a2293c5b90b66149a48ac383133518f623e863c919324f40eb81d9038e2564457892500aa2b54464407b80f605841d0404b80960e1a474c2e907bd23262d0896e916b185c4cd461f83b2247a01ec03d0c3d22ae2ce8981050f0a1c48a414d88fa11ac1e7814d0799227626084090ee916862d0859d12b2032c4b648958b3a23023cac8a5038e22a22d3c5b90b6e0da42d344318b6e16d427b84310b25032e2db85b30506032a3a5c5b908fa0c34239846b12de25941b483c28e8f1d2c2bf87468f1f25f42d0895c8e6f1db44f087748e6b036c3d986f5906205e43eb45c58b8a257a329c46b08f2194a366c39d013119be2dc85b7031a0d9c27684e08ca713ac20c463b8b56167c4b045c58b4226122cdc1c711d1158e3ca850f0f1d15761d68ad889ff0a0c2b143bf8a462b6a015c3bf00562ba227ec17f0fb106de02a81b6898b02941094109849e042225ac3290bfa0d62203c3430c010ff612b82dd13b10fbe1e288b487af0ca42fd889c872f256c0cb8126840f0b4435f41bb872e0f820d0c19f0342002c2628b0a81af012c06b41a9890a1cd20cdc309000a143417b821482bf0c6425a40878676194a01dc0870076036a043c15f0076) (ReplayFast.packedGroup 6 0xd340df801f0c0905e61a681bf02f217e42894179869a05840df8179069a06fc353860680330064124870684570cf411543d9832e09d217fc2ff08ea17a21eac54111410f3622d89f486c30b4416d42978d0e0d8207dc11301f506660cc8296878b09744d84379894a15721aec3f30ab90c2e242856b078a197a183c2df0b2d0bbe0b783cb03350b9e20583d484bf040c0ba402d805a049a113c34504bd081619c8226805700ac10242c188a2140a10fc48b043d04261608108851f17b423240b585fa02d213ec2f907b109ee015890883db0c7c0f642658b660d72064c339019104de2d8813684bf251c2184227848a089a11bc11104f507a620c81e883ef00ac47741f5805609f20e7c51513c102d618580b4838f0cfc1b941c587e2113c2754193895220e20c8c25d025226ba014c0a5114d006637b80190a261c7c525801f0e0d0066193851d0a1a00140df818f0322064c0c6801900520c3a071c0e30e0d06fe0c784e903a2070453d41798bde144a014c35103a50046014801082b71604064411982b60b9a073c2d70d7d007e50980e3003e129c22b89c481c7038c371401f8dc6039c392872b0e260cdc0bc89b30d761aac31386d30ace063400f811505ba0a3a073c0e7058e1c0a073c6e302f2039c4eb86e081cf0cdc07389b30e25039e19b86e3062a06440c686bb0d861aac32e834f0e4a048c313850d003e2a7412486f6815310d422e401180220d0c39584df00220d0c19f84d50b2a02a41a082ef0b02063c53c81ab0df502a6008833f0e05008e0cb823f1475007e2b586fe8023004400dc18f031a006448481c1123d00660c782648023006c008801f003206440c98329061e009c057852b031e063412f8005065214342e785f107ae0064013847f08ea136c26a818f032203a411a854d07c5006e26684df0036039c06e8119064a0d4c054857b004606fc286855b0dba28243a181070de106fe286855b0a4d02a608c832501ba0d4c07386f7003614342ad84cd09be15ec0c680a90a4e06fa054c011003e12dc054411981ba039c00d850d099a00440c8801909be064c00f830f08f611b423f8027015e0f3408c80230af607140b086a4838b133426f857b0a1a11fc00c802708da004400f80af079a071c0118507031e004400c818d00fa0e7c573837902a223e208cc01100320b841bb807c80470044011815d023106fe0df81f903ee28da0dfc9b903ea2722073c01b01ce073c19281bf031e063428588fd03ea265c0e28a2a839f039c1ac41c78046004408c818d129e23fc48c81f508d1039e0c88193038e0c3c0c6818f04bd006e0028ab30036039c0e3c35301b9039e192818f031a020407382df060e1cc40e381d111f9071e3a084d5031e064426f818d038e08fc3a1873b046e150c0ec87450b2a073a183c08105be06fc285819709aa063c0c884df031a15ac3a481c7047e149c39f82370a8607642ca8753039f16044ca41c7831e063447e41bf899a137c2bd818f031a0c1c0e78a77037e269a073c325099a137c2bd81c70dd61ba429b80e6838f063c0c681c703a215d20e3c325099a137c2bd8023002204640c7818d0a8e0c1c28381070a2d039e0c7818d032e0c1a00dc00515660c9400d80dd06a6039c28b85290e7213340c780110046137c2bd856b0e6601dc08c8469140a071c5034547831e06344fd81c713f114a60cb84e9831e06342744517864a1bfa073c6c90d96133426f818d0af6065c28b8a6c81bb063c0c681d28037004400f80cd015203742a38011003e033405484db099a14a400d80df031e29cc0c681c1024d006e06684db09aa13340c7819109be1e2c07382370035039e2a789ca81bb004400f80cd01520374073818f038e26fa2a3c9c701be2a3a29bc56b0de514ae0088019003e02a401340298322064c193851d00520c3a293c7430ad61d4228bc6d10ad61b2a289caf90e2d073e0e781bd1341142e398856b0e71141e36d856b0dbd11a639886d9020e1ba2232c51308d217a42328471158a0bd4285446985e20bf456284690a15140e2bb85068a03158c3bf44f389520e2c57644f184ae0b7414642078622081a276c24109b90d9e2c6858706cd13ae1c5843a89c3129c2fb83430bcd0fbe286888e870f15ac16883ee841315242a38366840b0814104830e80df01d40378024810b0fac2f083868027021401b801289b3140c279836689a70f540d38126899704a4096814c876712b41d9854707c512462cc888d0b25004e009868a83d3004c0f4429780260a5a23cc01314fd10c6009893e8833004c29b40c78026031a05ac0130169103600985de87ff004c28b43dd802614aa089c01302250e460098390875f004c1d743cb802629121c6c0130d9d0dae009861686d3004c4f7436780261382012c0130049012e553804a81ab035415a81b280f701ec3fe42ef8df608fc37b4265838e00ac0e88904845b00bc03e421f8646025c529407f80fe1ff20a6c013013a0ffa041c0130106009a065c82d108901fe3e381810fed01ee3e3817b0f45004e03f8013029a1c6a009caf700261c8a010c32302e9004e0108013064e01fc269829300f60d040f2866880f71b9c1c6871b00f6004c19380210526087c03f836b06d20f742548491086208b4394872f0646032c2eb86bb0d5616fc2868554845b0e34132871a8443))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6416b841a8a331964265446391a605d210dc5810586021c127821a837f17b40df40878636021a222c58306150f762228462821304241ee41bf851e150c0df85190aa514d611f892289c70ca424b89ad0b9a14642b684e288930bf443b410981b6112408443af868e0eba084c40902120672231c57f08c5042608480da8a57065c062800301e50f661f383d8821305ec10881090faa11144b4817b0fba1f6c2bf84630f961a6c2894109890614a40bd87dd0f92233c35d86bd0d56192c29587cb0cbe04243ed81c70f9914ae0bd87dd0afe1a6c3e68121059114a60bd87d48a4f030c29343d9919e200a16ac2d506320f62285c5c10d6a197453142118a1608443de87568423142c10887b48a4f01b4079451d8a5e1472285c50b08110ade06282b68a4b14fc2ac451d818a135a28bc0bd01820062285c50b01b513fe4e880f101e60ed427f4211842203142a280f301e2145c55e822c8a2f03144154513818a151426b450b833a0844279c4f30682141e06285450a0b2b5c281c0f101e613fe01780ae89e70d04278c1e515610f761ee87ae842313c406d821112161ed2278c0db042211260bd890b0fb1084622482110f5d112610883dd82f61f4a108c211070306743da421184220b2e3d2817b0f91084622480db059617ec040837305fa0844257807b06e60cfc2fd87a908560f72108c5fb06520e04290821509fe0842224c0db059605ec2fd808106e60cfc15e83290f9a1f74526858108921af4106862f0b590f7611f861c85970f7427887b90f5229342c086bd0c9602640e2811b05960a821eec4f101b61a6c24187a70f6e1ee432f849f067a1aa435b83dd0f5913c606d848309e205ec3ee87cd149a160416686bd0c9602640e2811b054113c60bd869b0fba1f2c3ed849f067a197c35486b707ba0262276c32916450b2616482a089d30cf42d8888089c7074c2ac44df832e07ea048c093012106760bd87d8822f15e408b819c89b705ec3ed4435867a1e92217c44f08690d9e217836684e70c6c139435d8b6e0d7207dc05101f507d64db81e50682066c19381f482b70ce40ad44d9865e14842e844d5866a0cdc40844cd858e293431884cb862613b220dc3170835088624f822086cf23cc1b344c3889e2b92055c0050156066a0eac1d51475128615784a1042112ee20084ba8157143405544bd82620712107c11302d507d60fa820e834716d40d14303860604041c6443f85d21f0a1ffc4a907fd07a6254843b087a0e4c2c581e8878b04cc1e241c194f6070451d442b8856210450f81b3036a10fa23ec47d11b2026225dc45309d50dc625e837084e7093c08382728583125c16044b9822a254a253c4f70751124e1c5868c892305bc4984481826a04cc00c447b87e210ea200c12f08f50f7622783dc846f0b2c4f5409f813e12bc39b889d0eb21ddc19381c30ef6100411b877888030a4c3b58a4d0d761aac24082838c4e0b8455a856713b9027e0bf84af0e6e22743ec817f064e027c3ed823786e614842fd838105fa0844040828312d5027e0bf81c30fba0c9c14987cd149a1aec35584850cbe1f2c1708403156a020417d84910fa6148c2008237013e0a8c3e84491880605fc3e68a4d0d82195424f83e90966110401d83f1022a0264037828d15ea0ed43cf88d889031da41c8876a88f704ac00c42a388a600640378a6a83df15f415141bf837e0a8a07ec01d01fa07ba134c63706220cd40ef8269157505f6240841e818f031c23d817d14ae213a240c69d12d505f63b9882f02fa1f5223fc32b09e111ee426877302fe1f521b1c3630ad104161b1810488eb0d8c328446d86c61a3a234c363098511961b1860c818f11943d840a7814e031a232c77302ee1f52231c2d50615106632d849086c315ac1b042c583560b141228a7087fb0e0429085250ade074c2a8413d8bee04f214bc19f0d420a5a1b2c3470b2210c21b1c4650dca10640bd8181090e05b41b283630e121cb436a85b1093e193c23186bb0d66293438284690e4e2ab431387010ace0c941fe44698dca10640bd86d503021c24232872d06ca0d8c32786bb149a1c1416f833f06520d5c2fd872088cb1b9420c81810e12242c390445b8686138a22bc497003e172221cc08b0a1a2d0a0c7c5b50bd20bfc178818f09021414562428f8a6a0a3a1ffc451092a0ffa218c4ad086110d61f884f3075a252c00989f287bb175c2ec857d0a5e0f72218c5e70bd61504304441b8b82090434142a183560a8220cc4190e311036252840c88331ab4387440d892617f425d43ff875a12e41f8817102de0ffc097839513f90ffe089801906fe106a1f9c48f16510f8e2ff891a87bb0e2c21c88d88797015c00c43af895a22c21c8c4851356293207dc0e911c9004600880fa85df004417740138022004a037c01100dd0da600884ca86cf004426c420980220822132c01106cd0536008814c83d300440f441d380221062063c011018d06fe008840c831f0044132418d80220ffa0bcc01107b9044e008811281c700441c840dd80220eba012c0110795007e008836880330094008c0dd0022038c0c7818d0032074a00dc11508b205e200cc0110032007a008c01b0021007e00f8706802306fc1a8801082f3186423b894a803f06340c7857502f20d340df83e3003e18221f1c34d037e0f8c2f9851287c7) (ReplayFast.packedGroup 6 0x1f6a182c0710925018e180835505fa00ec038806b0032053451e403f875a100c24c8063018602fc0a680190a920f3c038803f02c605ac14483050859004e009816887470cc4108420189b61eda0f6c6a90d62193431c824d0fbe08020d1c1a307de068c417406580ca07b21aec03b07f9068e1d18211095e114439b81a301310c360c087da85ff15041f680ef095a0bfc58785e3068e0d7433642e789520b9c18683fe87470e8c1f9c82f07df06043ea43a3895e0e8a1efc485090e1f6a1d1c3a30e690f4e41981810fb10e8e25c809883470fc4254838b00ee0e8c1bd84bb076a02fc1ef4063895216cc24c806303450ece1608210859716d41ff403990020b2c01c83b305c20c941498803156a1f2417d834310220f463428a4c878f255c552403985960ecc40781a700710ee63e4817f0ecd00e6170851b095e10dc17d8038876720140c087c88443110c11043a789a225d21c4c1ab03690dd62bf87ea86e70b344804367892a18641bb87bf08ee106c2104331813210bc0e242c7858e1552173c14508fa0b1e29e83ad06ba074c06e837d0d710aee0a680f08053029429182e70051083e228820e856312342d78319012e09cc2e086a90d661934309849a851f0da412e814c84e7143c04b89430b8109b657782c68473049c30a84d2846f04a4510413f801e002c09f40738ffa065c40d406d80e601b400c42299082186c07641ed83ce00620c5c99f029e280a09bc0a10c21035606a82b0803f007c09b860f10a904de37a801f10aa148409b801f10aa0cbc1f9818b0bf6069c22483588317007c42a85db003e21542908621106221140c5881a80cb100c032806b0049019604d8403080210ac0328024839301dc07a4137814a0d9a00fc855003e226409b41af8cb218dc15d41a78bf60c0209bc01f026e02b442a4137826e20c2058c541016106864ab8162826f04dc39a40238a8a072200fc7fd1036125c1398855003e17ec194837311ce116c1498a65066221640118a0f1016160412785b10632077c11b40238bf6008c436401f906209cc00f8855026e147c13682e3034e0dd2071c51f0bda0a3c22b853b0aa1007e0f6849704e62154071886f068a068428f893706d2097412880c1035e08e411a85390a7e0bd400f8228834f069c56541a181c607b40d0886e86ff02f456b41a1868a141c42a40e386fe215416883890342038c41e438984e604de0a0813701950dfe42a83c710b107b616982730fae07b4418425d84ba043421441ed90aa0f1c42c83190b6609040f686bf01960ffc42642378c16192411b41b594f606d454a427380f60dfc42a873507ae0ca42fd84970b9a159c276881b141e060c18c824f10b216c419d88e71016077c326863f04e61f5a1bfc37f104d0dd61ba883086ff21540e3873486eb0dd440d40eb95de0fec075436d80ee153a1b3c49916850d8e27486ba862b111c0c742c7834e18541e942bb92ce10e40fd41a3875a068a132c34d0e69068e24881a2841302fc0618019029a0dfc1e741a389520e245768367072a0942031c4ab093216cc1d6851115da12441d98395029a0f441d3820904ca0fdc03181a283ff12b406281fe84a305345a141ff8a9614420f4cb19057506fe03b8806831704dc42a83b903162154131826d037e198418888271016118432b8546837f17b442c418b90aa04dc1dc818310aa04dc2f68859031604c424b83f108a213642b981e883170c440c5418f8afe2434467418b9016039c426415b8afa25da09bc7fd10aa04dc0ad818b031e0cdc18988270b0214dc32b86b70a3a17520d0c313109a092435f418f9036226c42c418b8ffa098c13682e306ea0fec0d0840482b7060c42a813702b60db403f87d705a2025c24587e1037e2b4c12481970a6e1afc32c884d0c5a18dc320817502be040c2b3849714b1056e0df8858826f202c03f885506c6063c12881ff0fae209c2b282c7084a09040ef83150b02132c32b864702b604dc0c5825504a614c42368625040a2bec15042c784820c5435f884c83ff21fc43487f1012e221c16381df04820c4c26586590c6e0fbc0ff418f80fe0d8c19a885504a209040ef84630916063a231c7f106220b44265865708c2209a1b1c18310aa09443eb81ed0ffa025c0ef8241062a122c19a881b065a095c16e85370cb218b431b846284d315240b141ed8ffa122c19a824103be063e04b88590b6207b428c8241062a05b4316826902e902c62f684ad13fe02c448883e109ee063a128c80b1136206c1e387e10ffa1f5c04b82510cb209b4265425183be090431b84de820b0414234836304a209c22aec0c30031154e062846a8a9f11640b5449380d60062032c0c300c9114e229849286db0db440d454d862614da2a4c10b022200620f3c1e71479102e20583aa83071ecc145818289130b0c43a428b85161ed220dc103121d0fce3d984a515d602620c1c1830f550a1e14389b2855f108415789128307060c3d787b30f6a0fcc20d40e7848a039a1f9ca4b0f6e122418b83f30f720cdc2a487a514261ec44d986bb0d5616fc28686208a930fcc3dc833714961edc18b8a130f6226cc361865d05ae151e122834e88371ed420d87b2847b143c11e85c08a6f092416b834e89ff23ac2e0441b894a106c3d280c509fd106e35187b708361e8c28785c1012e08f611e86b08837)) (q (ReplayFast.packedGroup 6 0x2732076c17f0fa1038e3b4817f0f95004e03b8013057102ee17a80ba81b3293c35786430ad602ba05dc0c50f8902ce16981970496057a057c319032e2a82011c27105d6153200ac76d07a6005406280bf018602bc0598487004601d4257807f04ce20b4402809703be02ec06c825b0a1e15ac511877c81b315042f685588177044c0ef809702da2b1c05e8087103e012400c80710176114455740bb867a16c418f848702da0fcc20981d3136502be3b68015018a0f4c059816d004601d4257807f04ce201424a82e703460fcc0248065023202f41b180ae81671f3c011c181004502c6104804982520972011c76d0fb2008c07b80750f961f1c00a80b3009203143e4833504820b441b084cb04b6195c2f6862313fe0d1c2be82050231012603a87cb0f8e00540598111017a01243e4824103be08ac29784cd040e04641f9813108a60262024c0c50029008e3b68049004602f2024c3d3095e01fc189807504ce005416880c50f92090426e86590d56293c071825a80470f4c257807f00ea099c00a80c50f92090410382e707e500563b684af00fe01d413383190176008c1e987cf002a20140ef8049105a02c441a819704e502ee00a84af00fe01d41338319009220b40118ac70f9e20dc402816d067a077c043881f032e03b431a86b7119e175c0ad83f2802b012400a83d2809301d4257807f04ce09ac4ad819700922b7c257807f00ea099c0cb80ba8093012407984510005008e06c8023024a0f4c03a84af00fe099c0c080f70f920cd412083610162096a06cc02309aa049403a84af00fe099c0c0882d06261fd43e482cf032e0d3c06c80ec80470f4c092801588d6008c2a2850307c200541da84fb03750496092849500ea12bc03f826703020c4c3e487f503be0b3c0cb81af099504961e980f301e201ac147851281ef121c24187d2817712c45118a34809312c44ed80cd028208640798063000603dc0958425142a02ec0248699024903b611f81df0a6a07f404583bd01da0fec093426b84ce12bc1cb807e84cf204c0c087ca80830dec20f86a1008109464968a4e846f077c0b682b083a7077c35d860b0c5a05d41358267031d064612082068217110c161844480eb01d40ec80da80eb074c03a8347032101d60e9826300ea00fc0858237084a0bfa11bc10b03a6098c03a803f084a08dc077854113fe133c264852d0aad08de085889b03a702640ec825104c601d401f823703a60b74134c11506d908de212841283a70944085807704c601d401f81d90363116405e81190b0a10942cb803b153101d603a834903230fb40854119903e06043e6410b83b20f4a05ec0bd106d02be5808181160901d61288075011202bc085825705ba240c2a4816702520822085c0af00ea09440ec82090806104c04c807703a502be03a825103b202bc16e81190cd60822057c25100ea02240578257068a240c2a48209080608dc0948191053206c2057c07504a212bc0ec807f0412003c12c810b08060fcc2cb8af112520cb43028a97151a15fc124883680eb09440ec807505ba02ba12fc99109622672088c49f158e02f60c087dc815f144c1e9407584a22b7c03a82571206026403b816b022203ca03ac0af15be094404c840300ee01d415180bd01e504fe0c08832815f094404c807701e603d406080bd04d204fc5708acf015d096e1868834822302f42a44075822201d40b5425183b21db20c4c1890ec606043c3418982fe06243f241d983b2098c05682510d36144c0ec838084a30764204421d8f8e05fc3b241d985c20c9440a81d88413022403180c1029a284400c41d9956a0a4c17d8263007e109408a81d5834204fc494406582de0fd4032409d963a0ea2044c1eb017a0ec404e80888383070427381d10381074e1d483ab163a1a1c4c8419d833a076447a419d83aa26a2090c8f103b22b0a06ec52501ba156a056c03f007204840568209095e22740ce80db093a10943dc87b70f2e110c19e89b30afe0c8c35d86c10c5a1aac32a85bd0b7e12cc2b3850d07021a6c09d85970f5219ac0e987af050e23143d180990a4e22ec01287fa83a712bc24a836704a2117454c898300760b1c52881a300aa11bc1be821d04b6074a056c12101b602b43da419d81b6242c3da812181b6067434d817b0fba1f3419e89b30afe0484112c2cd0d7a192c150419d81b60c94591819c8413121424387a0834712541d6820880cb16d425683e4807f068c01f8065064a07b41708843034e1a6c55a82fb10a21f5442983d1104907b629487b080cb213c01fc1a3007e097c1db821105c20c9403283b70422210c1708483064a00e404f80ad079e0b2c2d7833d044a05b40bf83230eca13940ef809703da1aca12fc3b704220b8419284af05820204203835483db184c12f85c10642143c0f642cb8fba05fc3bd4065860219dc55a82fb0596100c01d807100d60192165c3b706ae0842160c3b7076508963ac87c704861f6a031c0f301e201ac0a6403f83460c941d182e1044a00fc03181a71086212434d83551096208c17d8a4d0d761aac4f687d280c70b8425782cb058223da01fc2e108060c94031803e86af114408a83c6807f0b8425782cb11ee0c9417085b3007d0b2e1a18ab4844b08943b8817f0fa5089617382e1064a12bc16582c10c0208941ab43ef89fa1dda1e7c77902fe) (ReplayFast.packedGroup 6 0x4c01c834d0ed9004e009801b010200fc05e8041015a07b2040c0130701006e00d801301de00fa00dc0870026006c0bd809d010209443d240878026006c0bd8108807f1024009c013010e03f44db82bd102a006c0bf8039013e1dcc040803f0ef61da42bf810c810f03f400983270526006c0bf8039013e1dcc040803f0ef60ee41ec82510d76038c35582828103020420480bd01ce0e04040c081007212bc39b83cf01c60b8447d83ee810300e4009808101fa280408585fb079d0206040803900260f3c03a810a8103006c0bf80390f0a004c01c801b02fe1e04040803f0312027c3b98443092e13642b382d3031d020600d803902fe1e0a00dc0db003610240408797007e1f7404383dd066207b2077c0ef03d90436221830a821300fc3dc401b81b603f40098327007200fc08487dd0fa6042c29182930f9a0e44071801b0131042e01c83ee8213004c1938039013e031c242803f02120fa43ee829304421f32084c0390eb103f601c876c81b7036c06683cf01b61f8c084801301fa01d62fd8074821313f406d40fd8a2a036e08480fd01b60f5c2fd8087017a1d540098075834e01d2084c7610072080207ec75f00720e0206dc4af01b61d6a077c3310179036e01c8734807f036c01f876d01b7036c01c890b07dd036e485838080eb246c17e8074815b03140c940418082036c0bd8081817a00e425787350f96020405640e7895e08041eb873481b7036c02080e700720f741c740e7817a00e401f83d70401010605e8039008200fc04e87a70103076405281f4808302f401c803f07ae01042fa8081057a1edc22180e703de0c2a073c039017a00fc02083d70bea098c01487b7092a020415e834308860c2c2be85e50bce14ec23880bd04da07040db819c808300e407387b9088615fc02040e7807e02f41eb80390f6d02f601c80870f6a02f4279803e817b02f406dc90b007d02f605e80db01ce03ba029c05301e503be01c8087013a1e5c3d787a30f4a1ee421a82370f6d039e2fd84e281b702f401c8087042202743d587a30f621e940c887b8817b00e4043809d042200fc30781ed0f2e1edc3dc84351345027605687a6807f00e406d403b82ce05a40358112807302642a9803b002600e401f81c306862ad440e403f81ce04fc01c803b04ce03bc465403b8072026403b80e7090e004c01d8327038603b41a1845b06aa0af4406845910b620a4556856b0356093c19c86a91416191c0818a25053500ee009809904c603f4086804905c60db201cc03b10ba004c05e809901b203f40078109007200fc40c4039802602740768099007602f406c80fd001e04242cb80390afe03b440e882905c222ec1ad40bd817a004c04c810b01b203f4429800f0211042e05e8013013a03b404c849f01b203f4007810910120afc41240bd80762174009809d01da02f419e833b100502f62bf8013013a03b4212859708861274073803b013226cc35e864b101a05b4414845904362a4a04ec3d30077004c04c8077017a03b401d807708b20274205825e817b039c08c809900ee056c01c8267017a00fc22188cf0d761aac08582950361056e009809900ee03d404d80a101ce060408c80fd017a096c4028109067a2ab44bd83f28233026400980770c1e04641ae82668233004c04c80770c1e098c07e845900920434171816a8217004c0c0825b103e2ab43138267022a159c23f40e780261f6404c807701ea029407383c30fd2070c050809b01fa0424092846b0f9e150400987c90faa1f6c08587cb01de10fc2ab8245041623f2085c44302160e1c08c857d075d039e04c80130fb201dc07a80a1013603f4084812501ce056c3e587cf007700ec180415b8fb2026403b8013024a03d4050809b01fa04240738ad10f921f7415f815a81cf004c0af80e70f960c5c01d83fd0fb5057e18880e78f921f7407387d482b71f3c07687cc82830c44122844c824b07942a280c515620d1426b411181b21572084c3f9097503f60e48527004903de190827280cb125403240ed864e0a4a056c263015900fe131803e81b3026c0f340878282042203ac32f10ed00560b780fc80270054009821c80830b4c1854015802a021c485801301da010407b831907be01d406c856b0cbe1aa435786b70c8605fc3bd82d3032e2084138810305da0bac13989b30ee2254c06340d980ea004c020817f0ef101d603a80ed08b20a5c009804101ee00543ed80d90f9a12f408840f780ea038a020c013002a021c1eb8603001a17ec07b8497065201d4532804081db004c076876e8083065c4dd401380ea026422c8077002a11ac07a801300820b7c04e825e815f01240574111832e1f743ea857f088629a418381248083067c57786970081021e04383ee815f068c0314087810e044400a87d9090e065c18c845b10b615ac32f82d30d5e190c05782751052040c16f836d107d021e0438111002a217442d84af0c022aa41c88828820b031407540878222005403a8329092e04143ec885d101a05b424f81df010e20a416f8a65032e0b4c41f807708b205a452181310886213a092c19705a6290a082c015065204443628293057a217424f83190fb21c74414816d032e093c5268581010e0cec35d86bd03c2078c320864b04de0a740d68104822301d440e40bb81761b1207bc00d00ea1da44d2881707d2))) (q (q (ReplayFast.packedGroup 6 0x4f41a0801900ca29044db8053096a001434d8033142601bc01b856b0a5621aa037c3a7164100de1698037148d0196002869b0556044c15e801900a60d0425a80050afa01bc3e3807100ca21aa038c56b0f22110425f85ff0ffd01be0388053010615ac16f818300ca211c03787d8810700641a084b500ca216a038c019000a03142528b0d03e209e4576406f820e087a029c69b00a62074032c0050556006434d834107c617fc01981c080a7006434d8a411039006634d809d0036014c0f3869b063a006401480fd00e615ac55686af0c8609d408380b1036d006605e801b068213c4056805303ce1a6c2b5850f063a03f4039801905da03da02dc1810b8205fa029c69b05a60272016c2d305b205ea002c02d003e001401c4037903a065c3ff402d8d5a00b416f80c501e203cc11680c100a600da002c0c500360d14278802d00e2006c037805b054a00dc246832305be1a6c002806501e2022c0a683f501ba040405c81030ace1f040ba406580ca048c286855a800b1a6c01680eb00e2006c037805b054a00dc16f834506a60224002850480cb060c191848d0d66184c02586af0c86027403d817300c9012e0418174800b0d4c07580f101e60014017823100fa11cc261804a8113016c2468323068a03c4079808b0146053403e816f07ea0ddc3318101020605d431986b50246189c2868567017213bc1b5855480df1a6c15481d701d601bc02580f28107041c04e400582e20014281407181fa01c42ff87d880e303f4270869b14021f1c03881050fe61f2c251819706ea29ba019c19f15de00cc07a4071868a2aac1ac406f868a0aa409a8133046a075c0f582bb0a0500de01682df0d361fe4060805a805b02ec0378071068a1a6c36282f305ee0be419382b3056a08cc0168089006e03ac07980f1005e1204025c073000500de078814d01fe0de2016c06f00e21b14193834505e60acc11980f301e200bc34d834501d60ad401680370096292400189d5145a04c406b807d147e167c1ce8ac880971a6c1a282b501d603cc01b802d01e200bc06681d113ca2a2402580b7150900de01b8003039a0b645448159030500de098803680e30d1450b406f845e06e202dc34503d1016602c81af012e056a02cc093011e057a026c467086500de16c8182804f123c1e64019891a0dc2005c15d16290016005816f05ee0d040028517018204e40138355006e05340c1814900b20aa4038400582de001405580a70335001600c800b000a143417b86ef113a142402d804d000a14340d285008017002c04c405b8bfe239a00cc02701060c2417b80050a1a07ca005c0c502de05c4037800b0032016c038c0d3019d002e002850d06120bdc0058027010607ca032c56b05a900ee03281a307a900ae195830f08f2066405081e0802700ac01d80db014a01c4015801301b203cc07a80c5018600942a48163025222ec0c380ef058a0672052c01304d101c603b818e8077004c06c803b00260364097840100e2083a015c0d90056029409784010256042a052c0d90056004c01d402b864e004c1aa83430d8a03b40408597117600fc1ad81888027029400d8125002603b4170890b0312007c01c803f01ce02740d484888027049407180db05ba0af400f8099008200ac0ab88bb014a06240c981bb0656160c01c803f017a06a412281ab002606d453c891d14e60b6c286811508b2177425383bd0ace106458389bc82af038c06d80d9060a055c335402b824a006c07180db05ba22ec00f834b0c0a02042cb8a8313162a540de8a6f04ee00ac2ad4125824a006a089c1e5018a075c11a834505c5038e089812f02ae04ac071411382fa03642288165031a0e54089418d88a211ea0bec4a9014a036400f807700d601c41828b2b02c2100c1fc89b1078a0c0c21d843d05e609841c984a102fa06340e585548077114401d41e185e6235a052c0a501ea0efc03b81e083cf007c01c401380260c5c51441e3882219fc0d6401380261e7200fc013003d060e0098182810b004c042404b8026012a0f0c013112107660098ad283a7004c50741c98026245a0ddc0130cc1035e00980d6836f004c3d941b18026217a0d7c0130f1906b6009844a833b004c4414193802621320c8c0130e29063e009883c8313004c4134187802622220c0c01310c105fe009887882f7004c3dd4179802621ea0b6c01310f905ae009887e82d3004c43241678026218a0afc0130fcd056e009875c8283004c1f5413f802621ba08cc0131125043600988968213004c43440ef802621c205ac179016a08ea073c01310b1036e00988310047036c4eb8013003e027407e8857062615ac55686af0d6a190c32e802281b7004c06d80e713ae215a073c0ef01ce04244eb8013155a1ad432e86af0c86123442a87fd10b20434009856b06220ccc413836103a22a82086c013068e01240868141101504362a181e5143a0dfc00c810b80e2038a084c9d701fb004c3eb40ef8026275c40d40e781b6275c04e8013109a004c19b89b30d761aac03f80e71346215a073c0130fde1fb432f80290351038e01280f481b7004c50d801e80e7004c03940bd80262112056c0130ff9008e16881970045027e0098774813b004c40d408785861182040c013110901060098830807f004c40540398026215a00dc8550027004c0c081870f2e) (ReplayFast.packedGroup 6 0x280a002c003013e03641f88001036e06242c0833b088202641c58527038a0adc08d8011007e10744aa852f044a1752000c0370d36004c0018053006e027c002803f0392005407e8001003a008c01c802703060b7c00489a30325009e08380348013000c004809e804707240018053021a042411b8118803b004c073800101fa004c0018053006e027c002803f039200e44d1800a801300bc04c40018006014c01b809f000a00fc00a818103be03f40b6848d004e00cc11f8001003a008c31586a9024607e402580af0011008e00a80fd000600dc04f8005007e06040ef823f003a004c0b581c90d6e26cc1988178803b0604001805302da05fc02d850f0d6218e401e40138026242c0204015802a070c00e8015802a008c34d8734802b039c0118003013e00dc014818300760cfc0168ab7000a00fc18a8193002a026201dc00300a6017c04e403780260102017c131037d004e001809f04ca004c1a68003013e00bc01b801d0a2500de01d8037001a0764084811905ae01ba01dc03b006e039a017c03701ce00ec001834d00a600ba01dc0030076027a01bc34d0e6a0d3400180530ba6181404f8045000600da022c55b0ab203cc07a83db00fa01a422c83c8803f1cd400d801f0006027c289842b096e000c02986050241007e00180530c0a027c00980810b2e2a5400d8003013e144c00f40238006019200ac44f07e2008a001c1cf003603f40bb804500b20054001803f00ea25a404e8039155a15ac35786b10c8618e4059400381fa01640e7801502ee011400180cd03be011c0418325014a0b8401c82fb091a0454050404780b2073c00d890b039203f40738177008a033404e8047038e0a4c01c82f705f2268c12180c7028a02f2023c00d031212342444045819a109a021c0ad012e02f201ac0bd015a15ac10f40318aaa006a011caf5055a13aa00fc0ab027e08fc0b3401d80821cd439b801f00260d94011803103fe0072018c3470e6e007c39a801300361504020836500460b74218858f0b12012401780c5044e045c05a402f81fa01fc01c803501950076035802f003a02fc031402f8a9200bc0948369060a03d2017c2dd04ae068417880d4802b023c07e400b8662064a004c28b036d001e2a287c48007073c02a824b015900060048003131a000451a8153000d0026001898d0002010c0228a0d143200240388a2c8013000c4c680451432011c51884fb008628340008a350b52168c51b8a8b1471001e0018001146a16ac2cf8a2d147201cc026802f1461000e0018001146a01dc0058001146a169420b8a368007000451a80610006283404c800b073628c40938001001201c40c18a19076e013c04240038132002c1cd8a31009a000451a8003000d002e0008a3500f2169451b8a3b0b3e28e42d58a2d009a28bc10b8a0d010e27ec142805d0012015c13d827f0016108c048835105ca279c00284c7029600c40c184c50029021e0a381e280f3026400083a080ef05444fd404d800228d42cf8a39088e0264026818306ee0edc517835f0cca19ec0a0812680e72cf42ba404d800228d421285a50b5628dc5168415001215d2017c001146a06b433e80e50709000e33886810359000604c845501320004518839d131a049c13d89070aea076c516800313a603440494003963a0aac070834505d201e400d85590aaa0d4c2e384310c0900060268a2f024e0e0c0438073000600044da802f01f603a439b805515b900061dd800080e7113c04c404d95be02641cf898d073219cc2078183029e27ea01ec31f107500d604b823d007d009e19183210f8d002601a8027001100d6039800902c205740268077006a00f203bc161001201340ae8692807b123c01e4073801205840f8400980120b7c04c80770e6d00260048037896e027a004c1cf03120af402a82e10012092c0c0800d063a15ac01b86af0c860744551403780aa060455687c680130b8402a83fb019a01cc01b802f15ba002201bc05507f626d406f8239006d01ce170807280b301640e74023869a008a055c249048a06c2053cab5064a045417082fb078d029604f8ab5098100ae19d85810d6e22b401540a383a603f4191848d0312039c04e865f00561aa2050c321051a0a242b381950b7a2b8c0fd409381e6027a03ec08707b61562007c00f002e01f2048c40d003d02261fa83cb14b501ae035869e800305040428679000203e2043c3a50131020e2dd800c80eb0b844cc803e80e701540394071931e01c427d84f909ea088a038cb39023a01a2037c3210a15016606680ad113a015607e8055013a074c02c83270636006c0e185fb0526039c01c8189005627da02fc56b00710156009809f102a00fc123805500be062202ac06f025a0b84153805514bd01be0768013013e20540d982e1007e091c46e818880b30164032c013013d016600d83270d22070c47380e7007e091c0c48581071100ae2c0833b0b620b0c12786b70c8e021c32685d5053a00fc0ee8a5480330bbc015400d8036006402c8039001a060c1eb8184801b00e402c801b00ca003403a81cf00b100360e780ad00de00dc066800d0bf60ca4560824b00e626d2037c1a7039d019600d805900720f5c0e74037819a00da02fc2e11332045402f88dc80b300e4029c01f013d00de048805902d1006601c801f013e05dc07e40058032)) (q (ReplayFast.packedGroup 4 0x324298825504a600141b9814b059100160008189059a039c0c8801f00aa159c002847502aa047c232400f859a0c9c0818151028616b414f8567049a00c42ac828d05220d440fb4009800e1acc30986a90002003407e848d0646007c007802102060024073818900560272007c3b70085002600080070d66184c35886750d5e083435486b701fa0edc006848d003e00240c1807b012e143c073818900421e4c27f82cd02a2117c0c989010782159c1b78099089e107a004c32505c22ad405382fb08a20752003c3b701fa000400f800d155a189c2e08567000e01ec02d832505c2277a003c00d01fa2ab4001809f013a0024003810f004a149c04c40078006027c07e8001001a2ab400f805503060274004809b0c4e0624091850d026e09f42b38913040600440798007011222ec01f81ab001e00940368057169e0aba007c0e70002007c19380550006027c00b866b04b2003c00c813b051a0014227835115010046001809f0136039c00081890b0203a4000818901ce007c19380550006027c0888513018622ec3358259007e006409d828d035600141a8818b1506113c05440098002003407e8003013e007c313818901ce048c2868137064e01542b380f101ea14cc10a8213050208a4028803f071a1e240d5866b0276113c00289c102e6) (q (ReplayFast.packedGroup 2 0x1c31381230ace143400286bb0c5a0d9c04c4007800602f4000818901ce1aa435b800587ce002a001c3b70002003407e848d0646007c001809f000e1aa435786b30d6e191c314820d0c26002402a81830146039c0c4858107ce0cec16685d5032614bc55e82ef001e05d40458095011a03d40fa8067007e) (ReplayFast.packedGroup 1 0x40018098800300144fa8000800b123c000400388aa000600d80130002000c00680fd091a0c8c0738189017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18329 : (runProg 6 (evenMask 217) (s18329,get4 s18329 0) p18329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have good : Claims4 f s18329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5222 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1120,Z7208,Z1120,Z1120⟩,(R u106 Z2166 106),(R Z3311 u124 124)⟩,⟨⟨(R Z193 u84 84),Z5658,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1347,(R Z7617 u64 64),Z1347,Z1347⟩,(R u109 Z2328 109),Z3729⟩,⟨⟨Z455,(R Z6246 u88 88),Z455,Z455⟩,(R u93 Z1492 93),(R u49 Z2682 49),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R u16 Z793 16),Z6644,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1761,(R u60 Z3006 60),Z4815⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5248 u15 15) u36 36) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R Z7493 u104 104),Z1158,Z1158⟩,(R u106 Z2187 106),Z3385⟩,⟨⟨Z285,Z5974,Z285,Z285⟩,Z1384,(R u45 Z2394 45),Z3861⟩,⟨⟨Z522,Z6408,Z522,Z522⟩,(R u29 Z1509 29),Z2775,(R (R (R Z4239 u15 15) u56 56) u79 79)⟩,⟨⟨(R Z931 u84 84),Z6815,(R Z931 u84 84),(R Z931 u84 84)⟩,(R (R Z1865 u104 104) u116 116),(R u60 (R u52 Z3061 52) 60),(R Z4919 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5275 u15 15) u36 36) u79 79),Z87,Z87⟩,⟨Z1203,(R Z7514 u104 104),Z1203,Z1203⟩,Z2242,Z3564⟩,⟨⟨Z332,Z6020,Z332,Z332⟩,Z1416,(R (R Z2487 u80 80) u104 104),Z3885⟩,⟨⟨Z565,(R Z6460 u88 88),Z565,Z565⟩,(R u93 Z1581 93),(R u103 Z2821 103),Z4422⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z6964,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,Z1949,Z3183,Z5023⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5438,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z7545 u64 64) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2305 45),Z3632⟩,⟨⟨Z369,Z6092,Z369,Z369⟩,Z1451,(R u113 Z2521 113),Z4118⟩,⟨⟨Z611,Z6528,Z611,Z611⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2933 113),(R Z4766 u78 78)⟩,⟨⟨(R u29 Z1050 29),(R Z7094 u64 64),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R (R u103 Z2026 103) u104 104),Z3246,(R Z5097 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5229 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,(R Z7291 u64 64),Z1139,Z1139⟩,(R u106 Z2174 106),(R Z3316 u124 124)⟩,⟨⟨Z244,(R Z5712 u36 36),Z244,Z244⟩,⟨Z1354,(R Z7636 u88 88),Z1354,Z1354⟩,(R u45 Z2337 45),Z3758⟩,⟨⟨Z476,(R Z6356 u88 88),Z476,Z476⟩,(R u93 Z1496 93),(R u113 Z2720 113),(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R u16 Z797 16),Z6704,(R u16 Z797 16),(R u16 Z797 16)⟩,(R (R Z1789 u36 36) u51 51),Z3038,(R Z4863 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5254 u15 15) u56 56) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,Z7499,Z1170,Z1170⟩,Z2199,Z3434⟩,⟨⟨(R Z294 u78 78),(R Z5984 u88 88),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1394,(R u109 (R u103 Z2419 103) 109),Z3873⟩,⟨⟨Z541,(R Z6418 u104 104),Z541,Z541⟩,(R u93 Z1530 93),Z2782,(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z936,(R (R Z6828 u64 64) u88 88),Z936,Z936⟩,(R (R Z1869 u104 104) u116 116),(R u60 Z3068 60),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5283 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1212 20),Z7520,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u60 Z2261 60),Z3574⟩,⟨⟨(R u103 Z345 103),Z6046,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u20 Z1421 20),(R u113 Z2508 113),Z3990⟩,⟨⟨(R u16 Z570 16),(R Z6468 u88 88),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u93 Z1594 93),(R u103 Z2830 103),Z4506⟩,⟨⟨(R u52 (R u20 Z998 20) 52),(R Z6979 u88 88),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,Z1969,Z3205,(R (R (R Z5059 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5502,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1315,Z7550,Z1315,Z1315⟩,(R u109 Z2315 109),Z3641⟩,⟨⟨Z380,Z6120,Z380,Z380⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2556 113),(R Z4130 u78 78)⟩,⟨⟨(R Z616 u80 80),Z6550,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u60 Z2950 60),(R (R Z4771 u15 15) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z7111 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2045,Z3261,(R Z5163 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5234 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u88 88),Z7310,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u106 Z2178 106),Z3333⟩,⟨⟨Z262,(R (R Z5779 u36 36) u56 56),Z262,Z262⟩,⟨Z1358,(R Z7669 u88 88),Z1358,Z1358⟩,(R u109 Z2357 109),Z3773⟩,⟨⟨Z499,(R Z6370 u104 104),Z499,Z499⟩,(R u29 Z1501 29),(R (R Z2757 u50 50) u56 56),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1799,Z3044,Z4889⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5263 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,(R Z7503 u88 88),Z1192,Z1192⟩,Z2223,Z3456⟩,⟨⟨(R Z299 u78 78),Z5994,(R Z299 u78 78),(R Z299 u78 78)⟩,Z1407,(R u16 Z2453 16),Z3877⟩,⟨⟨Z548,Z6430,Z548,Z548⟩,Z1553,Z2802,Z4318⟩,⟨⟨Z980,Z6903,Z980,Z980⟩,(R u109 Z1906 109),(R u45 (R u29 Z3121 29) 45),(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5301 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1261 29),(R Z7531 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u106 Z2272 106),Z3594⟩,⟨⟨Z360,(R Z6056 u88 88),Z360,Z360⟩,(R u60 Z1426 60),(R u113 Z2512 113),Z4042⟩,⟨⟨(R u16 Z578 16),(R Z6484 u88 88),(R u16 Z578 16),(R u16 Z578 16)⟩,Z1639,(R (R Z2887 u104 104) u116 116),(R Z4714 u56 56)⟩,⟨⟨(R u52 (R u20 Z1002 20) 52),Z7082,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,(R Z1974 u104 104),Z3209,(R (R (R (R Z5063 u15 15) u36 36) u78 78) u79 79)⟩⟩,⟨⟨⟨Z178,(R Z5546 u36 36),Z178,Z178⟩,⟨Z1329,(R Z7567 u88 88),Z1329,Z1329⟩,(R u109 Z2319 109),Z3647⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z6150,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u93 Z1484 93),(R u113 Z2612 113),(R (R Z4174 u56 56) u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6572 u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R (R Z1733 u36 36) u42 42) u50 50),(R u106 Z2982 106),(R (R Z4775 u15 15) u79 79)⟩,⟨⟨Z1095,Z7154,Z1095,Z1095⟩,(R u109 (R u106 Z2110 106) 109),Z3294,(R Z5186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5241 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z7489 u88 88),Z1148,Z1148⟩,(R u106 Z2183 106),Z3352⟩,⟨⟨Z269,Z5954,Z269,Z269⟩,⟨Z1380,(R Z7832 u64 64),Z1380,Z1380⟩,(R u109 Z2363 109),Z3823⟩,⟨⟨(R Z506 u78 78),Z6390,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u29 Z1505 29),Z2771,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z926,(R Z6806 u88 88),Z926,Z926⟩,Z1846,(R Z3049 u124 124),(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5268 u15 15) u36 36) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z7510 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2236,Z3531⟩,⟨⟨(R Z323 u39 39),Z6004,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1411,(R (R Z2483 u80 80) u104 104),Z3881⟩,⟨⟨(R Z560 u79 79),(R Z6452 u88 88),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1564 29),Z2817,Z4362⟩,⟨⟨(R Z986 u84 84),Z6956,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1936,(R u109 (R u93 Z3151 93) 109),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5306 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R Z7538 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2283 106),Z3615⟩,⟨⟨(R u16 Z364 16),(R Z6070 u104 104),(R u16 Z364 16),(R u16 Z364 16)⟩,(R u60 (R u20 Z1433 20) 60),(R u113 Z2516 113),Z4062⟩,⟨⟨Z600,Z6496,Z600,Z600⟩,(R (R Z1656 u80 80) u88 88),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z4751 u15 15) u78 78) u79 79)⟩,⟨⟨(R u52 (R u20 Z1008 20) 52),(R Z7087 u104 104),(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,(R u103 Z2021 103),(R Z3235 u64 64),(R (R (R (R Z5069 u15 15) u56 56) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5620,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1337,(R Z7576 u88 88),Z1337,Z1337⟩,(R u109 Z2323 109),Z3690⟩,⟨⟨(R u1 Z408 1),(R Z6186 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1488 93),(R u113 Z2616 113),(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u16 Z789 16),(R Z6620 u104 104),(R u16 Z789 16),(R u16 Z789 16)⟩,Z1751,(R u106 Z2992 106),(R (R Z4782 u15 15) u79 79)⟩,⟨⟨Z1114,Z7202,Z1114,Z1114⟩,(R u109 Z2122 109),Z3304,(R (R (R Z5212 u15 15) u36 36) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5223 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z7220,Z1127,Z1127⟩,(R u106 Z2170 106),(R Z3312 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z5667 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,(R Z7632 u64 64),Z1348,Z1348⟩,(R u45 Z2331 45),Z3735⟩,⟨⟨Z459,Z6350,Z459,Z459⟩,(R u93 Z1493 93),(R u113 Z2708 113),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨(R u16 Z794 16),Z6646,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1765,(R u60 Z3009 60),(R Z4855 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5249 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,Z7494,Z1161,Z1161⟩,(R u106 Z2188 106),Z3386⟩,⟨⟨Z286,Z5978,Z286,Z286⟩,Z1385,(R u109 Z2409 109),Z3864⟩,⟨⟨(R Z533 u15 15),Z6410,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u29 Z1510 29),Z2776,(R (R (R Z4240 u15 15) u56 56) u79 79)⟩,⟨⟨(R Z932 u84 84),(R Z6817 u64 64),(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1866 u104 104),(R u60 Z3062 60),(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5276 u15 15) u36 36) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1204,Z7515,Z1204,Z1204⟩,(R u60 Z2248 60),Z3566⟩,⟨⟨(R u103 Z333 103),Z6024,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u60 Z1417 60),(R (R (R u49 Z2505 49) u50 50) u51 51),Z3886⟩,⟨⟨(R u16 Z566 16),(R (R Z6462 u88 88) u104 104),(R u16 Z566 16),(R u16 Z566 16)⟩,(R u93 Z1583 93),Z2822,(R Z4454 u56 56)⟩,⟨⟨(R u20 Z994 20),Z6969,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1956,Z3195,Z5042⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5459,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z7547,Z1307,Z1307⟩,(R u45 Z2312 45),Z3633⟩,⟨⟨(R u16 Z370 16),Z6096,(R u16 Z370 16),(R u16 Z370 16)⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2553 113),(R (R (R Z4122 u15 15) u78 78) u79 79)⟩,⟨⟨(R Z612 u80 80),Z6534,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2934 113),(R Z4767 u78 78)⟩,⟨⟨(R u29 Z1051 29),Z7100,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R (R u103 Z2027 103) u104 104),Z3258,(R Z5143 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5230 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z7307,Z1140,Z1140⟩,(R u106 Z2175 106),Z3321⟩,⟨⟨Z247,(R (R Z5757 u36 36) u56 56),Z247,Z247⟩,⟨Z1355,(R Z7641 u88 88),Z1355,Z1355⟩,(R u45 Z2338 45),Z3762⟩,⟨⟨Z488,Z6362,Z488,Z488⟩,(R u93 Z1497 93),Z2731,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6710 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u103 Z1796 103),Z3041,(R (R Z4864 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5258 u15 15) u36 36) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,(R Z7500 u64 64),Z1172,Z1172⟩,Z2209,Z3451⟩,⟨⟨(R Z295 u78 78),Z5988,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1395,(R u109 Z2420 109),Z3874⟩,⟨⟨Z542,(R Z6420 u104 104),Z542,Z542⟩,(R u93 Z1531 93),Z2783,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u20 Z941 20),Z6887,(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R Z1870 u104 104) u116 116),(R u60 (R u52 Z3072 52) 60),(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5284 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1213 20),(R Z7521 u64 64),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R (R Z2264 u36 36) u42 42),Z3575⟩,⟨⟨(R Z347 u79 79),Z6050,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u60 (R u20 Z1422 20) 60),(R u113 Z2509 113),Z3998⟩,⟨⟨(R u16 Z572 16),(R Z6474 u88 88),(R u16 Z572 16),(R u16 Z572 16)⟩,(R Z1604 u79 79),(R u103 Z2833 103),Z4512⟩,⟨⟨(R u52 (R u20 Z999 20) 52),(R (R Z6981 u64 64) u88 88),(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,Z1970,Z3206,(R (R (R Z5060 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z172,(R Z5504 u56 56),Z172,Z172⟩,⟨Z1317,(R Z7551 u64 64),Z1317,Z1317⟩,(R u109 Z2316 109),Z3642⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z6122 u88 88),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u29 Z1473 29),(R u113 Z2557 113),(R Z4138 u78 78)⟩,⟨⟨(R Z617 u80 80),Z6554,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z2959 60),(R (R Z4772 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z7121,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R (R Z2051 u36 36) u39 39) u56 56),Z3263,(R (R Z5179 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5236 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),(R Z7312 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u106 Z2179 106),Z3337⟩,⟨⟨Z263,Z5810,Z263,Z263⟩,⟨Z1359,(R Z7671 u88 88),Z1359,Z1359⟩,(R u109 Z2358 109),Z3774⟩,⟨⟨(R u106 Z500 106),(R Z6372 u104 104),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u29 Z1502 29),Z2762,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6803,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z1808 103),(R Z3046 u124 124),(R Z4890 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5264 u15 15) u56 56) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z7504 u88 88) u104 104),Z1193,Z1193⟩,Z2224,Z3458⟩,⟨⟨Z300,Z5996,Z300,Z300⟩,Z1408,(R Z2456 u64 64),Z3878⟩,⟨⟨Z554,Z6436,Z554,Z554⟩,(R u29 Z1554 29),(R (R (R Z2810 u39 39) u51 51) u56 56),(R Z4330 u36 36)⟩,⟨⟨(R Z983 u84 84),Z6918,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 (R u103 Z1911 103) 109),(R u109 (R u93 Z3141 93) 109),(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5302 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z7532,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2277,Z3596⟩,⟨⟨(R u16 Z361 16),Z6062,(R u16 Z361 16),(R u16 Z361 16)⟩,(R u60 (R u20 Z1428 20) 60),(R u113 Z2513 113),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u16 Z583 16),(R Z6486 u88 88),(R u16 Z583 16),(R u16 Z583 16)⟩,Z1645,(R (R Z2888 u88 88) u116 116),Z4730⟩,⟨⟨(R u52 (R u20 Z1004 20) 52),(R Z7083 u88 88),(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,Z1975,Z3211,(R (R (R Z5064 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z180,(R Z5555 u56 56),Z180,Z180⟩,⟨Z1330,(R (R Z7570 u88 88) u104 104),Z1330,Z1330⟩,(R u109 Z2320 109),Z3651⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z6170,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u93 Z1485 93),(R u113 Z2613 113),(R Z4182 u78 78)⟩,⟨⟨(R u16 Z682 16),(R Z6604 u104 104),(R u16 Z682 16),(R u16 Z682 16)⟩,(R (R Z1735 u36 36) u50 50),(R u106 Z2989 106),(R (R Z4778 u15 15) u79 79)⟩,⟨⟨Z1107,Z7155,Z1107,Z1107⟩,(R u109 (R u106 Z2115 106) 109),Z3298,(R (R Z5189 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5242 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,Z7490,Z1149,Z1149⟩,(R u106 Z2184 106),Z3359⟩,⟨⟨Z276,Z5958,Z276,Z276⟩,Z1381,Z2382,Z3830⟩,⟨⟨Z512,Z6394,Z512,Z512⟩,(R u29 Z1506 29),Z2772,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z927,Z6807,Z927,Z927⟩,Z1848,(R Z3050 u124 124),(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5271 u15 15) u36 36) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R (R Z7511 u64 64) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2237,Z3536⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z6010,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,Z1412,(R Z2484 u80 80),Z3882⟩,⟨⟨(R Z561 u79 79),(R Z6454 u88 88),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u29 Z1566 29),Z2818,Z4370⟩,⟨⟨Z988,(R Z6958 u64 64),Z988,Z988⟩,Z1937,Z3158,Z4986⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5308 u15 15) u56 56) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z7539 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2286,Z3617⟩,⟨⟨Z366,Z6076,Z366,Z366⟩,Z1440,(R u113 Z2517 113),Z4070⟩,⟨⟨Z601,(R Z6502 u104 104),Z601,Z601⟩,(R (R Z1657 u80 80) u88 88),(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z4757 u78 78)⟩,⟨⟨(R u52 (R u20 Z1009 20) 52),Z7088,(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,(R u103 Z2022 103),Z3242,(R (R (R Z5071 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5638,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1342,(R (R Z7577 u64 64) u88 88),Z1342,Z1342⟩,(R u109 Z2324 109),Z3691⟩,⟨⟨(R u65 Z434 65),Z6214,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1489 93),(R u113 Z2617 113),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R u16 Z790 16),(R Z6622 u104 104),(R u16 Z790 16),(R u16 Z790 16)⟩,(R u106 Z1753 106),(R Z2994 u124 124),(R (R Z4783 u15 15) u79 79)⟩,⟨⟨Z1116,(R Z7203 u88 88),Z1116,Z1116⟩,(R u109 Z2128 109),Z3305,(R (R Z5213 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5224 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z7224,Z1128,Z1128⟩,(R u106 Z2171 106),(R Z3313 u124 124)⟩,⟨⟨(R u65 Z221 65),Z5693,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R Z7634 u88 88),Z1349,Z1349⟩,(R u45 Z2332 45),Z3739⟩,⟨⟨Z465,Z6352,Z465,Z465⟩,(R u93 Z1494 93),(R u113 Z2713 113),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R u16 Z795 16),Z6648,(R u16 Z795 16),(R u16 Z795 16)⟩,(R (R Z1787 u36 36) u39 39),Z3018,Z4857⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5252 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z7497,Z1167,Z1167⟩,Z2189,Z3424⟩,⟨⟨Z289,Z5980,Z289,Z289⟩,Z1388,(R u109 (R u103 Z2410 103) 109),Z3866⟩,⟨⟨(R Z534 u15 15),Z6412,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u93 Z1527 93),Z2778,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R Z933 u84 84),(R Z6818 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,(R (R Z1867 u104 104) u116 116),(R u60 (R u52 Z3066 52) 60),(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5280 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1206 20),Z7517,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2249,Z3570⟩,⟨⟨(R u103 Z336 103),Z6030,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u20 Z1418 20),(R u113 Z2506 113),Z3974⟩,⟨⟨Z567,(R (R Z6464 u88 88) u104 104),Z567,Z567⟩,(R u93 Z1590 93),(R u103 Z2823 103),Z4466⟩,⟨⟨(R u20 Z995 20),(R (R Z6974 u88 88) u104 104),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1960,Z3198,(R Z5043 u56 56)⟩⟩,⟨⟨⟨Z139,Z5476,Z139,Z139⟩,⟨Z1309,Z7548,Z1309,Z1309⟩,(R u109 Z2313 109),Z3635⟩,⟨⟨(R u16 Z371 16),Z6114,(R u16 Z371 16),(R u16 Z371 16)⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2554 113),(R (R (R Z4123 u15 15) u78 78) u79 79)⟩,⟨⟨(R Z613 u80 80),Z6536,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),Z2942,(R (R Z4769 u15 15) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R Z7107 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u103 Z2028 103) u104 104),Z3259,(R Z5147 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5231 u15 15) u56 56) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,(R Z7308 u88 88),Z1141,Z1141⟩,(R u106 Z2176 106),Z3325⟩,⟨⟨Z256,(R Z5774 u36 36),Z256,Z256⟩,⟨Z1356,(R (R Z7642 u64 64) u88 88),Z1356,Z1356⟩,(R u45 Z2339 45),Z3763⟩,⟨⟨(R u106 Z489 106),Z6366,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u93 Z1498 93),Z2734,(R (R (R Z4213 u15 15) u36 36) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6794 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z1797 103),Z3042,Z4871⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5259 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R Z7501 u88 88),Z1186,Z1186⟩,Z2219,Z3452⟩,⟨⟨(R Z297 u78 78),Z5990,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1396,(R u109 (R u103 Z2422 103) 109),Z3875⟩,⟨⟨Z546,Z6422,Z546,Z546⟩,(R u93 Z1533 93),Z2785,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R u20 Z944 20),(R Z6889 u88 88),(R u20 Z944 20),(R u20 Z944 20)⟩,(R u109 (R u103 Z1899 103) 109),(R (R u60 Z3075 60) u64 64),(R (R (R Z4927 u15 15) u36 36) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5298 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,Z7522,Z1254,Z1254⟩,(R u106 Z2269 106),Z3589⟩,⟨⟨Z353,Z6052,Z353,Z353⟩,(R u60 Z1423 60),(R u113 Z2510 113),Z4016⟩,⟨⟨Z574,(R Z6480 u88 88),Z574,Z574⟩,Z1606,Z2835,(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R u20 Z1000 20),(R (R Z7015 u64 64) u104 104),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R Z1971 u104 104),Z3207,(R (R (R Z5061 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z174,Z5527,Z174,Z174⟩,⟨Z1321,(R Z7565 u64 64),Z1321,Z1321⟩,(R u109 Z2317 109),Z3644⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z6124 u88 88),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u29 Z1477 29),(R u113 Z2558 113),(R Z4156 u78 78)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6560,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1705 65) 113),(R u106 Z2978 106),(R (R Z4773 u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),Z7125,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R (R Z2053 u36 36) u39 39) u56 56),Z3292,(R (R Z5183 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5237 u15 15) u36 36) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z7313,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u106 Z2180 106),Z3339⟩,⟨⟨Z265,Z5856,Z265,Z265⟩,⟨Z1360,(R (R Z7687 u64 64) u88 88),Z1360,Z1360⟩,(R u109 (R u106 Z2360 106) 109),Z3816⟩,⟨⟨(R u106 Z501 106),Z6374,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1503 29),Z2763,(R (R Z4233 u15 15) u79 79)⟩,⟨⟨Z883,Z6804,Z883,Z883⟩,(R u103 Z1809 103),(R Z3047 u124 124),(R Z4899 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5266 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),(R Z7505 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2225,Z3527⟩,⟨⟨(R Z321 u15 15),(R Z5998 u104 104),(R Z321 u15 15),(R Z321 u15 15)⟩,Z1409,Z2467,Z3879⟩,⟨⟨Z558,Z6440,Z558,Z558⟩,(R u29 Z1555 29),Z2815,Z4334⟩,⟨⟨(R Z984 u84 84),(R Z6947 u88 88),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u109 (R u103 Z1912 103) 109),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4933 u15 15) u56 56) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5303 u15 15) u56 56) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),Z7536,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u106 Z2279 106),Z3613⟩,⟨⟨(R u16 Z362 16),Z6064,(R u16 Z362 16),(R u16 Z362 16)⟩,(R u60 Z1429 60),(R u113 Z2514 113),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z589,(R Z6488 u88 88),Z589,Z589⟩,(R (R Z1653 u80 80) u88 88),(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z4733 u78 78)⟩,⟨⟨(R u52 (R u20 Z1005 20) 52),Z7084,(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,(R Z1976 u104 104),(R Z3233 u64 64),(R (R (R Z5067 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z182,Z5593,Z182,Z182⟩,⟨Z1333,(R Z7571 u88 88),Z1333,Z1333⟩,(R u109 Z2321 109),Z3675⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6178,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u93 Z1486 93),(R u113 Z2614 113),(R Z4184 u78 78)⟩,⟨⟨Z696,(R Z6610 u104 104),Z696,Z696⟩,(R (R (R Z1736 u36 36) u42 42) u50 50),Z2990,(R (R Z4779 u15 15) u79 79)⟩,⟨⟨Z1108,Z7156,Z1108,Z1108⟩,(R u109 (R u106 Z2116 106) 109),Z3299,(R (R Z5208 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5243 u15 15) u56 56) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,Z7491,Z1154,Z1154⟩,(R u106 Z2185 106),Z3375⟩,⟨⟨Z277,Z5962,Z277,Z277⟩,Z1382,(R u45 Z2383 45),Z3854⟩,⟨⟨Z516,(R Z6402 u88 88),Z516,Z516⟩,(R u29 Z1507 29),Z2773,(R (R (R Z4237 u15 15) u56 56) u79 79)⟩,⟨⟨Z929,(R Z6810 u104 104),Z929,Z929⟩,Z1853,(R u60 (R u52 Z3054 52) 60),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5272 u15 15) u36 36) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z7512,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2238,Z3540⟩,⟨⟨Z329,Z6012,Z329,Z329⟩,Z1413,(R (R Z2485 u80 80) u104 104),Z3883⟩,⟨⟨(R Z563 u79 79),(R Z6456 u88 88),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u29 Z1568 29),(R u103 Z2819 103),Z4376⟩,⟨⟨(R u20 Z990 20),(R Z6959 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1940,(R Z3181 u64 64),Z5007⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5309 u15 15) u56 56) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z7543 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2293 u124 124),Z3619⟩,⟨⟨(R u16 Z367 16),Z6082,(R u16 Z367 16),(R u16 Z367 16)⟩,Z1442,(R u113 Z2518 113),(R Z4106 u56 56)⟩,⟨⟨Z605,(R Z6504 u104 104),Z605,Z605⟩,(R (R Z1658 u80 80) u88 88),(R u113 Z2921 113),(R Z4763 u78 78)⟩,⟨⟨Z1042,Z7092,Z1042,Z1042⟩,(R (R u103 Z2024 103) u104 104),Z3244,(R (R (R Z5072 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5645,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1344,Z7586,Z1344,Z1344⟩,(R u109 Z2325 109),Z3725⟩,⟨⟨(R u65 Z440 65),Z6218,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1490 93),(R Z2626 u116 116),(R (R Z4200 u15 15) u79 79)⟩,⟨⟨(R u16 Z791 16),(R Z6624 u104 104),(R u16 Z791 16),(R u16 Z791 16)⟩,(R u106 Z1755 106),Z2999,Z4804⟩,⟨⟨Z1117,Z7204,Z1117,Z1117⟩,(R u106 Z2164 106),Z3306,(R (R Z5217 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5225 u15 15) u36 36) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1131,(R Z7235 u88 88),Z1131,Z1131⟩,(R u106 Z2172 106),(R Z3315 u124 124)⟩,⟨⟨(R u65 Z226 65),Z5701,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R (R Z7635 u88 88) u104 104),Z1353,Z1353⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨Z471,(R Z6354 u88 88),Z471,Z471⟩,(R u93 Z1495 93),(R u113 Z2714 113),(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R u16 Z796 16),Z6680,(R u16 Z796 16),(R u16 Z796 16)⟩,(R (R (R Z1788 u36 36) u39 39) u51 51),Z3037,Z4858⟩⟩,⟨⟨⟨Z35,(R (R Z5253 u15 15) u79 79),Z35,Z35⟩,⟨Z1169,Z7498,Z1169,Z1169⟩,Z2198,Z3427⟩,⟨⟨Z292,(R Z5982 u88 88),Z292,Z292⟩,Z1391,(R u109 Z2411 109),Z3868⟩,⟨⟨Z536,Z6416,Z536,Z536⟩,(R u93 Z1528 93),Z2781,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z934,(R Z6826 u88 88),Z934,Z934⟩,(R Z1868 u116 116),(R u60 (R u52 Z3067 52) 60),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5281 u15 15) u56 56) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1207 20),Z7519,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u60 Z2252 60),Z3572⟩,⟨⟨(R u103 Z342 103),Z6036,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u60 Z1420 60),(R u113 Z2507 113),(R (R Z3984 u15 15) u79 79)⟩,⟨⟨Z569,(R Z6466 u88 88),Z569,Z569⟩,(R u93 Z1592 93),(R u103 Z2827 103),Z4492⟩,⟨⟨(R u52 (R u20 Z996 20) 52),(R Z6977 u88 88),(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,Z1967,Z3199,(R (R (R Z5058 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z141,(R Z5477 u56 56),Z141,Z141⟩,⟨Z1310,Z7549,Z1310,Z1310⟩,(R u109 Z2314 109),Z3639⟩,⟨⟨(R u16 Z373 16),Z6116,(R u16 Z373 16),(R u16 Z373 16)⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2555 113),(R (R (R Z4124 u15 15) u78 78) u79 79)⟩,⟨⟨(R Z614 u80 80),(R Z6538 u104 104),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2946,(R (R Z4770 u15 15) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7110 u88 88) u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2029 103),Z3260,(R Z5160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5233 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),Z7309,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u106 Z2177 106),Z3327⟩,⟨⟨Z261,(R (R Z5775 u36 36) u56 56),Z261,Z261⟩,⟨Z1357,(R (R Z7662 u88 88) u104 104),Z1357,Z1357⟩,(R u109 (R u106 Z2356 106) 109),Z3767⟩,⟨⟨(R u106 Z495 106),Z6368,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u93 Z1499 93),Z2754,(R (R (R Z4215 u15 15) u36 36) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6798 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z1798 103),Z3043,(R Z4872 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5262 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R Z7502 u88 88),Z1187,Z1187⟩,Z2222,Z3455⟩,⟨⟨(R Z298 u78 78),Z5992,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1406,Z2435,Z3876⟩,⟨⟨Z547,Z6424,Z547,Z547⟩,(R u93 Z1535 93),Z2787,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨Z979,(R Z6893 u104 104),Z979,Z979⟩,(R u109 Z1905 109),(R u45 (R u29 Z3115 29) 45),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5299 u15 15) u56 56) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z7524,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u106 Z2270 106),Z3591⟩,⟨⟨(R u16 Z355 16),(R Z6054 u88 88),(R u16 Z355 16),(R u16 Z355 16)⟩,(R u20 Z1424 20),(R u113 Z2511 113),(R Z4034 u56 56)⟩,⟨⟨(R u16 Z576 16),(R Z6482 u88 88),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1628 u64 64),Z2868,Z4692⟩,⟨⟨(R u20 Z1001 20),Z7054,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z1972 u104 104),Z3208,(R (R (R Z5062 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z176,Z5537,Z176,Z176⟩,⟨Z1328,(R Z7566 u64 64),Z1328,Z1328⟩,(R u109 Z2318 109),Z3645⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6130,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u29 Z1483 29),(R Z2574 u116 116),(R Z4168 u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6564,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1712,Z2979,(R (R (R Z4774 u15 15) u36 36) u79 79)⟩,⟨⟨Z1091,Z7126,Z1091,Z1091⟩,(R (R (R Z2055 u36 36) u39 39) u56 56),Z3293,(R Z5185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5238 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),Z7318,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u106 Z2182 106),Z3351⟩,⟨⟨Z267,Z5868,Z267,Z267⟩,⟨Z1375,(R Z7732 u64 64),Z1375,Z1375⟩,(R u109 (R u106 Z2361 106) 109),Z3821⟩,⟨⟨(R u106 Z505 106),Z6382,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u29 Z1504 29),Z2764,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R u20 Z894 20),(R Z6805 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1815,(R Z3048 u124 124),(R (R (R Z4904 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5267 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z7509 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2235,Z3528⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z6000 u104 104),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,Z1410,Z2473,Z3880⟩,⟨⟨(R Z559 u79 79),(R Z6450 u88 88),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1557 29),(R u103 Z2816 103),Z4336⟩,⟨⟨(R Z985 u84 84),(R Z6951 u104 104),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1924,(R u109 (R u93 Z3150 93) 109),(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5305 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z7537,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2281 106),Z3614⟩,⟨⟨Z363,Z6066,Z363,Z363⟩,(R u60 (R u20 Z1431 20) 60),(R u113 Z2515 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z599,Z6494,Z599,Z599⟩,(R Z1655 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z4734 u15 15) u79 79)⟩,⟨⟨(R u52 (R u20 Z1007 20) 52),Z7086,(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,(R u103 Z2016 103),(R Z3234 u64 64),(R (R (R Z5068 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨Z185,Z5603,Z185,Z185⟩,⟨Z1335,(R Z7575 u88 88),Z1335,Z1335⟩,(R u109 Z2322 109),Z3689⟩,⟨⟨Z406,Z6182,Z406,Z406⟩,(R u93 Z1487 93),(R u113 Z2615 113),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u16 Z788 16),(R Z6618 u104 104),(R u16 Z788 16),(R u16 Z788 16)⟩,(R u106 Z1749 106),(R u106 Z2991 106),(R (R (R Z4780 u15 15) u56 56) u79 79)⟩,⟨⟨Z1111,Z7174,Z1111,Z1111⟩,(R u109 Z2121 109),Z3300,(R (R Z5211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5247 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,Z7492,Z1155,Z1155⟩,(R u106 Z2186 106),Z3382⟩,⟨⟨Z283,Z5966,Z283,Z283⟩,Z1383,(R u45 Z2385 45),Z3860⟩,⟨⟨Z520,(R Z6404 u88 88),Z520,Z520⟩,(R u29 Z1508 29),Z2774,(R (R (R Z4238 u15 15) u56 56) u79 79)⟩,⟨⟨(R Z930 u84 84),Z6811,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1859,(R u60 (R u52 Z3060 52) 60),(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5273 u15 15) u36 36) u56 56) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1202 20),Z7513,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2241,Z3563⟩,⟨⟨(R u103 Z330 103),Z6016,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u20 Z1415 20),(R (R Z2486 u80 80) u104 104),Z3884⟩,⟨⟨(R Z564 u79 79),(R Z6458 u88 88),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1580 93),Z2820,Z4414⟩,⟨⟨(R u20 Z992 20),(R Z6963 u104 104),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1943,(R Z3182 u64 64),(R Z5015 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5426,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z7544 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2303 45),Z3620⟩,⟨⟨(R u16 Z368 16),Z6086,(R u16 Z368 16),(R u16 Z368 16)⟩,Z1445,(R u113 Z2519 113),Z4114⟩,⟨⟨Z606,Z6508,Z606,Z606⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2927 113),(R (R Z4764 u56 56) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z7093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u103 Z2025 103) u104 104),Z3245,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5646,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1346,Z7614,Z1346,Z1346⟩,(R u109 Z2326 109),Z3726⟩,⟨⟨(R u65 Z447 65),Z6222,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1491 93),Z2681,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R u16 Z792 16),Z6636,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u106 Z1756 106),(R u60 Z3005 60),(R Z4809 u56 56)⟩,⟨⟨Z1119,(R Z7207 u104 104),Z1119,Z1119⟩,(R u106 Z2165 106),Z3310,(R (R (R Z5218 u15 15) u56 56) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18329 ok18329)
