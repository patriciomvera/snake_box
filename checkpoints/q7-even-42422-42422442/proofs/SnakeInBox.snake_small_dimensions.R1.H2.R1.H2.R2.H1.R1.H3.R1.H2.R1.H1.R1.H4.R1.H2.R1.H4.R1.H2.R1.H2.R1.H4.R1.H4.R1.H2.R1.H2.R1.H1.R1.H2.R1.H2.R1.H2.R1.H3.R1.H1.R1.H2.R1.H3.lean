import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s17339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172014) (lf 57349) (lf 57349)) (lf 29140480991253) (lf 123709622509781) (lf 3547567)) (node (node (lf 13624254603) (lf 16510050422) (lf 13624254603) (lf 13624254603)) (lf 1564851) (lf 141302345474257) (lf 954846689523949592)) (node (node (lf 117108525670533) (lf 13959856148) (lf 117108525670533) (lf 117108525670533)) (lf 1646665) (lf 16040943787) (lf 963853888912719896)) (node (node (lf 10478164998020038606868) (lf 135256305746036) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 123159329734856) (lf 135255903944894) (lf 123155772080156))) (node (node (node (lf 1409392645) (lf 109963377180726) (lf 1409392645) (lf 1409392645)) (lf 1499191) (lf 761931) (lf 3490127)) (node (node (lf 112710479093893) (lf 134154378240116) (lf 112710479093893) (lf 112710479093893)) (lf 4228309039) (lf 1892547) (lf 98959536521251)) (node (node (lf 87421443301511) (lf 8707836062781040951318) (lf 87421443301511) (lf 87421443301511)) (lf 110514274869385) (lf 16040935654) (lf 954846689523925016)) (node (node (lf 999886538786652302) (lf 1153030368606601272) (lf 999886538786652302) (lf 999886538786652302)) (lf 119311307415701) (lf 3178765) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 1515577) (lf 6241820749) (lf 3539291)) (node (node (lf 14026907785) (lf 8707691939896383438856) (lf 14026907785) (lf 14026907785)) (lf 1614019) (lf 15638241445) (lf 1335360)) (node (node (lf 31337759301653) (lf 134152767569976) (lf 31337759301653) (lf 31337759301653)) (lf 5302231115) (lf 1103514964915290292) (lf 7822131141761518780444)) (node (node (lf 10847144907794593103878) (lf 1044949475913433156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311441748167) (lf 3522847) (lf 12214255660))) (node (node (node (lf 1188989884648439812) (lf 10403102742) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 516157) (lf 1843423) (lf 3482023)) (node (node (lf 46732801155093) (lf 8560262102494514708488) (lf 46732801155093) (lf 46732801155093)) (lf 7822338331541218279556) (lf 16577847527) (lf 15033172035)) (node (node (lf 119309428007061) (lf 16376266868) (lf 119309428007061) (lf 119309428007061)) (lf 8707854109071898132676) (lf 7986683961) (lf 810733700068573212)) (node (node (lf 3154485291) (lf 8781623065464292442182) (lf 3154485291) (lf 3154485291)) (lf 48934106603593) (lf 3522869) (lf 12214255662)))) (node (node (node (node (lf 1204357) (lf 98961281515572) (lf 1204357) (lf 1204357)) (lf 64324987297813) (lf 123709622509721) (lf 3211591)) (node (node (lf 7453250302387237781643) (lf 1071957873766367259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362575925) (lf 1153045214564942032) (lf 107212853051420)) (node (node (lf 7822230220957683957892) (lf 936849887495389204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 57730333745223) (lf 7315497005) (lf 83568118579224)) (node (node (lf 846763051944411276) (lf 8707691955289546227748) (lf 846763051944411276) (lf 846763051944411276)) (lf 14295916691) (lf 3195139) (lf 6715425577628246376478))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 65424767508503) (lf 1810643) (lf 3539285)) (node (node (lf 25840603750407) (lf 81372987424776) (lf 25840603750407) (lf 25840603750407)) (lf 1564855) (lf 1925283) (lf 548908)) (node (node (lf 118207768879239) (lf 130852890460196) (lf 118207768879239) (lf 118207768879239)) (lf 119311039013061) (lf 24696963176) (lf 109961363914776)) (node (node (lf 303139) (lf 8707836081472738623544) (lf 303139) (lf 303139)) (lf 9003002018649834406084) (lf 3162391) (lf 954849988058923038))) (node (node (node (lf 2617434119) (lf 13690847308) (lf 2617434119) (lf 2617434119)) (lf 35737953558553) (lf 15101305037) (lf 3440993)) (node (node (lf 1543675923) (lf 7969876220142187741192) (lf 1543675923) (lf 1543675923)) (lf 46734412161093) (lf 16443547813) (lf 13423370312)) (node (node (lf 48932092846103) (lf 13960249412) (lf 48932092846103) (lf 48932092846103)) (lf 1679437) (lf 7986798647) (lf 85766202294300)) (node (node (lf 1368229) (lf 8560262135479863541828) (lf 1368229) (lf 1368229)) (lf 122610110881943) (lf 3309861) (lf 13422362668))) (node (node (node (lf 10268778631) (lf 13154607172) (lf 10268778631) (lf 10268778631)) (lf 1007677) (lf 1826975) (lf 3424633)) (node (node (lf 86321931657363) (lf 101164465455116) (lf 86321931657363) (lf 86321931657363)) (lf 47834058006599) (lf 16577781927) (lf 702645109988229144)) (node (node (lf 972878684850667668) (lf 134154915053656) (lf 972878684850667668) (lf 972878684850667668)) (lf 8707854107422429315212) (lf 1693418338862825560) (lf 85767141982236)) (node (node (lf 61026049777679) (lf 1044953874765250648) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348761) (lf 3522871) (lf 116553870213166)))) (node (node (node (node (lf 1597575) (lf 112162266251316) (lf 1597575) (lf 1597575)) (lf 101716973625493) (lf 119311307448473) (lf 3539273)) (node (node (lf 24740957888517) (lf 972885279906660420) (lf 24740957888517) (lf 24740957888517)) (lf 4094074909) (lf 106994141370981130044981282) (lf 963877533110681628)) (node (node (lf 47832447000599) (lf 13959872534) (lf 47832447000599) (lf 47832447000599)) (lf 48933166948361) (lf 15906717900) (lf 6715425574329711493144)) (node (node (lf 8117414155484147122316) (lf 1062963872409681958) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 48933972369429) (lf 3326211) (lf 7822230222052832739358))) (node (node (node (lf 13221601413) (lf 13690830912) (lf 13221601413) (lf 13221601413)) (lf 135802102669463) (lf 1827019) (lf 3473751)) (node (node (lf 10671480971) (lf 101164197019656) (lf 10671480971) (lf 10671480971)) (lf 1441187619047702584) (lf 7047258149) (lf 548910)) (node (node (lf 100615985488007) (lf 135251071254566) (lf 100615985488007) (lf 100615985488007)) (lf 119310502109321) (lf 16577880243) (lf 10201186328)) (node (node (lf 1400995) (lf 9003074058645175894072) (lf 1400995) (lf 1400995)) (lf 9003002017000365523092) (lf 3391773) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 123158993305676) (lf 10134610055) (lf 10134610055)) (lf 4362543157) (lf 14832738461) (lf 3539297)) (node (node (lf 14161191059) (lf 7969885227341442498568) (lf 14161191059) (lf 14161191059)) (lf 97926681115941660810297348) (lf 7047274535) (lf 117653516173379)) (node (node (lf 48932092846089) (lf 13960265798) (lf 48932092846089) (lf 48932092846089)) (lf 12249124496039062568972) (lf 16577781943) (lf 10469343260)) (node (node (lf 1908903) (lf 1153049061109858372) (lf 1908903) (lf 1908903)) (lf 118211661586583) (lf 3309863) (lf 963886874261880876))) (node (node (node (lf 13490004101) (lf 1704091) (lf 13490004101) (lf 13490004101)) (lf 417835) (lf 193520556818524) (lf 3539321)) (node (node (lf 117108525670547) (lf 8560172032700990390284) (lf 117108525670547) (lf 117108525670547)) (lf 98531217821732469624815622) (lf 860233) (lf 6715326495137909162008)) (node (node (lf 237595) (lf 135255500439656) (lf 237595) (lf 237595)) (lf 12322848423038629232654) (lf 1007731) (lf 109961632350236)) (node (node (lf 12282405043) (lf 140753327751276) (lf 12282405043) (lf 12282405043)) (lf 6510288981) (lf 3522875) (lf 13422362670)))) (node (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (lf 9002857885867424759972) (lf 977398781112287384) (lf 3359055)) (node (node (lf 13758472331) (lf 118761215451224) (lf 13758472331) (lf 13758472331)) (lf 1564735) (lf 1876163) (lf 878301993499017246)) (node (node (lf 84023517546404981246148614) (lf 936849887629606934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12101532535098123534344) (lf 7449960495) (lf 819738699360550936)) (node (node (lf 10551960982613777399830) (lf 9002893914660080746552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 102762974726248130400632852) (lf 3178761) (lf 100066161770526))) (node (node (node (lf 7231862348606289805445) (lf 14227767360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9076653869361651925142) (lf 1810525) (lf 3391835)) (node (node (lf 14026924173) (lf 17180983304) (lf 14026924173) (lf 14026924173)) (lf 565315) (lf 6778560549) (lf 12214362166)) (node (node (lf 7896026202252887867526) (lf 118759604551736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8560262138234951729288) (lf 7852433461) (lf 123155503644696)) (node (node (lf 12148056197) (lf 8560181070686570725444) (lf 12148056197) (lf 12148056197)) (lf 65426781003799) (lf 3359007) (lf 376876))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 101717107974297) (lf 6376054863) (lf 3285391)) (node (node (lf 1220629) (lf 1044949471886901256) (lf 1220629) (lf 1220629)) (lf 125908377247941) (lf 6912794663) (lf 14227767363)) (node (node (lf 101715094462601) (lf 17181491270) (lf 101715094462601) (lf 101715094462601)) (lf 112713566560397) (lf 7986913369) (lf 918820090991198236)) (node (node (lf 1908921) (lf 1098992671576195142) (lf 1908921) (lf 1908921)) (lf 9076798002144061571222) (lf 3457327) (lf 12080021550))) (node (node (node (lf 13490135177) (lf 15570264168) (lf 13490135177) (lf 13490135177)) (lf 1564861) (lf 141302345490649) (lf 3383707)) (node (node (lf 99516071190661) (lf 135249460641806) (lf 99516071190661) (lf 99516071190661)) (lf 963880284776317062) (lf 7449976939) (lf 7822131139562495524888)) (node (node (lf 1302683) (lf 135255768875116) (lf 1302683) (lf 1302683)) (lf 123709085556937) (lf 17248936127) (lf 963856087936253980)) (node (node (lf 16308953267) (lf 9076897081329353392216) (lf 16308953267) (lf 16308953267)) (lf 5973385241) (lf 3440961) (lf 117653516173358))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819754092523339828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 33538930286629) (lf 119311441764553) (lf 3195205)) (node (node (lf 11476787339) (lf 16509788278) (lf 11476787339) (lf 11476787339)) (lf 1564843) (lf 141302345441489) (lf 1008913529116033048)) (node (node (lf 117110136348821) (lf 118757188632596) (lf 117110136348821) (lf 117110136348821)) (lf 48933166964805) (lf 1941613) (lf 10200907800)) (node (node (lf 10478164998020038606860) (lf 17181868148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1728595) (lf 2105568) (lf 10603560990))) (node (node (node (lf 2483134469) (lf 112162400469046) (lf 2483134469) (lf 2483134469)) (lf 34638441930791) (lf 1007711) (lf 3539279)) (node (node (lf 918820095354028164) (lf 1044953871208480856) (lf 918820095354028164) (lf 918820095354028164)) (lf 4228309023) (lf 1892515) (lf 4295327779)) (node (node (lf 100615985504407) (lf 8781623039076013375510) (lf 100615985504407) (lf 100615985504407)) (lf 119311039013063) (lf 7449976937) (lf 10201071640)) (node (node (lf 999903581552459926) (lf 1044949475108126776) (lf 999903581552459926) (lf 999903581552459926)) (lf 134704738771093) (lf 3244303) (lf 7822338308443889827870))) (node (node (node (lf 1543626759) (lf 8265105225299742343240) (lf 1543626759) (lf 1543626759)) (lf 35737953558581) (lf 6241820701) (lf 3318163)) (node (node (lf 1712269) (lf 1153022668803866632) (lf 1712269) (lf 1712269)) (lf 1630403) (lf 16443613413) (lf 548928)) (node (node (lf 48929945346069) (lf 135252279214136) (lf 48929945346069) (lf 48929945346069)) (lf 15772262603) (lf 134705476960436) (lf 86871887822876)) (node (node (lf 10847144912192639614982) (lf 1062963874422947908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 135804250415315) (lf 3178789) (lf 112155286831148))) (node (node (node (lf 9740205143286557491204) (lf 11006861348) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 499763) (lf 15101321375) (lf 3539313)) (node (node (lf 29139004465157) (lf 8707836055084459556872) (lf 29139004465157) (lf 29139004465157)) (lf 8412634141899923931268) (lf 16040911047) (lf 15033983072)) (node (node (lf 119309428007049) (lf 16510484598) (lf 119309428007049) (lf 119309428007049)) (lf 8117504253868195217548) (lf 7852597337) (lf 7822230220953321111580)) (node (node (lf 128654337392778) (lf 8707908146763358076998) (lf 128654337392778) (lf 128654337392778)) (lf 5973401685) (lf 3359031) (lf 109955995140142)))) (node (node (node (node (lf 1597573) (lf 12080119860) (lf 1597573) (lf 1597573)) (lf 93091568025198314593337364) (lf 119311441666201) (lf 3293511)) (node (node (lf 1155085) (lf 1071957874639224888) (lf 1155085) (lf 1155085)) (lf 4362575917) (lf 1153045214564909264) (lf 878300893853155356)) (node (node (lf 1237015) (lf 1044949472692207636) (lf 1237015) (lf 1237015)) (lf 48933166964745) (lf 130307833233612) (lf 954846689523777560)) (node (node (lf 990878240020267148) (lf 936849888703348774) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430134419) (lf 3219847) (lf 810734798640676894))) (node (node (node (lf 10000343173) (lf 109956397858880) (lf 10000343173) (lf 10000343173)) (lf 34638307581975) (lf 1810635) (lf 3359063)) (node (node (lf 43432789794823) (lf 6124994647185017716744) (lf 43432789794823) (lf 43432789794823)) (lf 1564831) (lf 1990851) (lf 107214597963822)) (node (node (lf 118209782161559) (lf 135250937036836) (lf 118209782161559) (lf 118209782161559)) (lf 128107132035269) (lf 24696946792) (lf 112160387203096)) (node (node (lf 319523) (lf 9002983986652628320312) (lf 319523) (lf 319523)) (lf 8117540287063797563540) (lf 3424537) (lf 10603839518))) (node (node (node (lf 4764917767) (lf 7896161338824648720460) (lf 4764917767) (lf 4764917767)) (lf 4362543159) (lf 15101304989) (lf 3473761)) (node (node (lf 82814444134824463330082835) (lf 8560172030501967134728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 55531042086981) (lf 15369543845) (lf 954875276826345539)) (node (node (lf 31337759285257) (lf 118760409858116) (lf 31337759285257) (lf 31337759285257)) (lf 59928551661581) (lf 7986667575) (lf 85767141818396)) (node (node (lf 12416508069) (lf 8707836088069808390212) (lf 12416508069) (lf 12416508069)) (lf 135804250415303) (lf 3162407) (lf 13690830892))) (node (node (node (lf 13490004103) (lf 13154345028) (lf 13490004103) (lf 13490004103)) (lf 516139) (lf 1843297) (lf 3449251)) (node (node (lf 99516071190675) (lf 130851279847436) (lf 99516071190675) (lf 99516071190675)) (lf 56630687948871) (lf 15503777959) (lf 85772107743256)) (node (node (lf 7969822186296669536392) (lf 135254426697816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8707854109071898083468) (lf 1693418338862694456) (lf 954848888547180572)) (node (node (lf 11142328850567594852390) (lf 1062968273274765400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 5973401673) (lf 3359035) (lf 117653516058670)))) (node (node (node (node (lf 1204363) (lf 12080234548) (lf 1204363) (lf 1204363)) (lf 134702591025301) (lf 123709622395033) (lf 3391821)) (node (node (lf 42334217805837) (lf 1044942876092203076) (lf 42334217805837) (lf 42334217805837)) (lf 4094009373) (lf 1892581) (lf 10469531676)) (node (node (lf 47830836371475) (lf 118757322850326) (lf 47830836371475) (lf 47830836371475)) (lf 57729259970569) (lf 15906668748) (lf 810731500105793560)) (node (node (lf 1302559) (lf 1098992669428711462) (lf 1302559) (lf 1302559)) (lf 48933972254741) (lf 3449251) (lf 7896017198347805163550))) (node (node (node (lf 11074183301) (lf 116553870327872) (lf 11074183301) (lf 11074183301)) (lf 135801968320663) (lf 1728715) (lf 3490135)) (node (node (lf 10671480967) (lf 13959757832) (lf 10671480967) (lf 10671480967)) (lf 175926223028284) (lf 7315693637) (lf 12080144436)) (node (node (lf 118208171532423) (lf 107764488110136) (lf 118208171532423) (lf 118208171532423)) (lf 8560262142083443769540) (lf 2007157) (lf 7896161310237346398232)) (node (node (lf 1466531) (lf 9076897063737167347768) (lf 1466531) (lf 1466531)) (lf 9003002018649834291348) (lf 3440925) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 14227767374) (lf 11208351879) (lf 11208351879)) (lf 3825639449) (lf 6510338135) (lf 3162467)) (node (node (lf 12013723795) (lf 8560181037701221892104) (lf 12013723795) (lf 12013723795)) (lf 117111747322053) (lf 7449927751) (lf 1335374)) (node (node (lf 10330573028832560988180) (lf 118760544075846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12249124504285601153036) (lf 16577650871) (lf 819740897712652316)) (node (node (lf 1515685) (lf 972891882009591878) (lf 1515685) (lf 1515685)) (lf 135804116066455) (lf 3457325) (lf 14227767340))) (node (node (node (lf 1253513) (lf 1704059) (lf 1253513) (lf 1253513)) (lf 417819) (lf 193520556818520) (lf 3187075)) (node (node (lf 86321931657349) (lf 7969885229540465754124) (lf 86321931657349) (lf 86321931657349)) (lf 127008023060679) (lf 15638257865) (lf 711652308303462424)) (node (node (lf 253979) (lf 17181769832) (lf 253979) (lf 253979)) (lf 12322920480632667160590) (lf 1007723) (lf 918820091125661724)) (node (node (lf 12148170899) (lf 8707908156658962727000) (lf 12148170899) (lf 12148170899)) (lf 53332287332377) (lf 3350935) (lf 112155421147182)))) (node (node (node (node (lf 1409359877) (lf 900819985864589366) (lf 1409359877) (lf 1409359877)) (lf 9002857885867424759956) (lf 1008925627905540248) (lf 3408207)) (node (node (lf 10537246853) (lf 129756331606043) (lf 10537246853) (lf 10537246853)) (lf 4362592311) (lf 1876131) (lf 10940039198)) (node (node (lf 87421443301523) (lf 972891878788366358) (lf 87421443301523) (lf 87421443301523)) (lf 114912455614661) (lf 7449927759) (lf 100065759117336)) (node (node (lf 10551960982613777399822) (lf 1153029269094957112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 119311307530437) (lf 3211529) (lf 86866653610014))) (node (node (node (lf 1006706695) (lf 14362001472) (lf 1006706695) (lf 1006706695)) (lf 9076626847213796245654) (lf 6510321749) (lf 3440987)) (node (node (lf 1171593) (lf 7305658325498614562824) (lf 1171593) (lf 1171593)) (lf 581699) (lf 15906709733) (lf 13087719478)) (node (node (lf 7896026205551422750854) (lf 127555697705016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8560262142083443769480) (lf 134706416615636) (lf 6641539521041959993372)) (node (node (lf 1026919682161262724) (lf 8707755023276515573828) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 103366625961301253300994070) (lf 3440927) (lf 98960341893164))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 12416639129) (lf 6376054815) (lf 3375473)) (node (node (lf 29139004465171) (lf 1062963870396416008) (lf 29139004465171) (lf 29139004465171)) (lf 117111747289221) (lf 16040927463) (lf 14228676692)) (node (node (lf 119309428007063) (lf 14497218648) (lf 119309428007063) (lf 119309428007063)) (lf 121510062301381) (lf 7986913337) (lf 954848888547033116)) (node (node (lf 1908873) (lf 1107999870830952518) (lf 1908873) (lf 1908873)) (lf 9076798001593970114710) (lf 3506479) (lf 100059853537326))) (node (node (node (lf 1006739467) (lf 15838961772) (lf 1006739467) (lf 1006739467)) (lf 1548467) (lf 141302345490641) (lf 819738699561877528)) (node (node (lf 117108257235077) (lf 17181032462) (lf 117108257235077) (lf 117108257235077)) (lf 1035937878814244998) (lf 16040960235) (lf 86871619387416)) (node (node (lf 1269907) (lf 17181802604) (lf 1269907) (lf 1269907)) (lf 14027432137) (lf 140753999085790) (lf 10469621788)) (node (node (lf 8929043885775664726162) (lf 9076897090125446414440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288969) (lf 3473729) (lf 639022))))) (node (node (node (node (node (lf 1106053) (lf 7379517383576880857140) (lf 1106053) (lf 1106053)) (lf 31339638464533) (lf 119311441764505) (lf 3342661)) (node (node (lf 13624270987) (lf 2097307) (lf 13624270987) (lf 13624270987)) (lf 855787295240175770) (lf 1013431976714764496) (lf 10201096216)) (node (node (lf 7822122132367603810436) (lf 135249863294996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 57729259987013) (lf 7315742765) (lf 83567179055128)) (node (node (lf 85837127663780156267462668) (lf 17181884534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 5839167571) (lf 3162371) (lf 86865713938462))) (node (node (node (lf 4630618117) (lf 12214452278) (lf 4630618117) (lf 4630618117)) (lf 31339772698647) (lf 104576584825608356753915930) (lf 3391829)) (node (node (lf 1171471) (lf 1044953869060997208) (lf 1171471) (lf 1171471)) (lf 4228243487) (lf 1990891) (lf 360483)) (node (node (lf 118208171548823) (lf 101166076067876) (lf 118208171548823) (lf 118208171548823)) (lf 128107132035271) (lf 202317522370664) (lf 900803493592891416)) (node (node (lf 999903581552459918) (lf 1062963873617641528) (lf 999903581552459918) (lf 999903581552459918)) (lf 121510330671253) (lf 3391763) (lf 7896125284738862252062))) (node (node (node (lf 2617368583) (lf 123158724870216) (lf 2617368583) (lf 2617368583)) (lf 31339772813337) (lf 6241755165) (lf 3375457)) (node (node (lf 1712265) (lf 7305793433487435923464) (lf 1712265) (lf 1712265)) (lf 1663171) (lf 15906676933) (lf 1597504)) (node (node (lf 31337759301641) (lf 17181376568) (lf 31337759301641) (lf 31337759301641)) (lf 13758980235) (lf 2023543) (lf 85764994334748)) (node (node (lf 15503646887) (lf 1098992671441977412) (lf 15503646887) (lf 15503646887)) (lf 119311441748119) (lf 3195173) (lf 5235015724))) (node (node (node (lf 1188989885655097350) (lf 12348489755) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 499755) (lf 1827031) (lf 3252619)) (node (node (lf 46732801187861) (lf 8707908112678497615880) (lf 46732801187861) (lf 46732801187861)) (lf 8412670170696942895236) (lf 16040911015) (lf 6641530511643681980440)) (node (node (lf 828746454143238280) (lf 2097360) (lf 828746454143238280) (lf 828746454143238280)) (lf 8707800064226900869260) (lf 7852597305) (lf 98966515908636)) (node (node (lf 59926403915789) (lf 8781695123058330501190) (lf 59926403915789) (lf 59926403915789)) (lf 48934106603545) (lf 3408183) (lf 112155286831150)))) (node (node (node (node (lf 1138823) (lf 7822338320538517733428) (lf 1138823) (lf 1138823)) (lf 101716973740181) (lf 123709622493385) (lf 3424585)) (node (node (lf 24740957888523) (lf 891820488761327684) (lf 24740957888523) (lf 24740957888523)) (lf 4362575901) (lf 1153045214430691536) (lf 878301993364799516)) (node (node (lf 30238650343447) (lf 1098992668220751892) (lf 30238650343447) (lf 30238650343447)) (lf 57729259986953) (lf 15906717924) (lf 963853888912736280)) (node (node (lf 990895282651873428) (lf 8560172046994641551398) (lf 990895282651873428) (lf 990895282651873428)) (lf 8929188018558074372242) (lf 3260675) (lf 7527082316872943042590))) (node (node (node (lf 13221568645) (lf 13422362688) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123407855638) (lf 1810587) (lf 3408215)) (node (node (lf 43433863667727) (lf 7305586267904576503816) (lf 43433863667727) (lf 43433863667727)) (lf 1441187619047702584) (lf 8929278100447367282850) (lf 4295344163)) (node (node (lf 100615985488019) (lf 101166210285606) (lf 100615985488019) (lf 100615985488019)) (lf 114912455598217) (lf 7986913395) (lf 954846689524039704)) (node (node (lf 1351843) (lf 9076770962947600744504) (lf 1351843) (lf 1351843)) (lf 9003002018649834406036) (lf 3490073) (lf 7896161313535881281566))) (node (node (node (lf 4765048839) (lf 116561923440716) (lf 4765048839) (lf 4765048839)) (lf 3825655833) (lf 14832804045) (lf 3490145)) (node (node (lf 10134659219) (lf 8707745983091911983112) (lf 10134659219) (lf 10134659219)) (lf 46734412128261) (lf 7449944167) (lf 954875284275494988)) (node (node (lf 48929945329673) (lf 135253084520516) (lf 48929945329673) (lf 48929945329673)) (lf 12249124504285601153092) (lf 16577880247) (lf 954848888547016732)) (node (node (lf 1515687) (lf 8707908145663846449220) (lf 1515687) (lf 1515687)) (lf 119311441649815) (lf 3211559) (lf 116553870327852))) (node (node (node (lf 10268778631) (lf 13288824902) (lf 10268778631) (lf 10268778631)) (lf 516123) (lf 1585320401457348696) (lf 3473785)) (node (node (lf 117108257235091) (lf 135249326424076) (lf 117108257235091) (lf 117108257235091)) (lf 47834057990151) (lf 1908841) (lf 711652306961285144)) (node (node (lf 972878684850667656) (lf 17181638744) (lf 972878684850667656) (lf 972878684850667656)) (lf 61028197523471) (lf 1693418338057388088) (lf 10469507100)) (node (node (lf 11142328850567594852366) (lf 1071986467645800556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5973401625) (lf 3391803) (lf 524334)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 134702322458773) (lf 8265118743802991411352) (lf 3457357)) (node (node (lf 9887797121270128132100) (lf 972886381565771846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12685058205) (lf 1925349) (lf 13087506460)) (node (node (lf 47830836371463) (lf 135249997512726) (lf 47830836371463) (lf 47830836371463)) (lf 57730333745161) (lf 1957999) (lf 810731501045317656)) (node (node (lf 10551816850382935736334) (lf 936856486981173304) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 64327135043605) (lf 3482023) (lf 98966650126366))) (node (node (node (lf 13221666949) (lf 117653516173376) (lf 13221666949) (lf 13221666949)) (lf 7010591510958326464662) (lf 1663131) (lf 3539287)) (node (node (lf 86871016292486) (lf 118756383326216) (lf 86871016292486) (lf 86871016292486)) (lf 175926223028280) (lf 7315693605) (lf 13087703092)) (node (node (lf 118209782210711) (lf 108863999754296) (lf 118209782210711) (lf 118209782210711)) (lf 7969930299079227113608) (lf 7852679221) (lf 116558433779736)) (node (node (lf 10773348923200854310916) (lf 936857587298123844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1761367) (lf 3473693) (lf 100059182383148))) (node (node (node (lf 13355835527) (lf 14362001486) (lf 13355835527) (lf 13355835527)) (lf 4362543129) (lf 6510338127) (lf 3309923)) (node (node (lf 14161207443) (lf 8707754990291166740488) (lf 14161207443) (lf 14161207443)) (lf 112713432342661) (lf 7449927719) (lf 639043)) (node (node (lf 101715094462613) (lf 127556637229126) (lf 101715094462613) (lf 101715094462613)) (lf 12249124504285601103884) (lf 1112522164304265398) (lf 85766202310684)) (node (node (lf 1908901) (lf 1044949476047650886) (lf 1908901) (lf 1908901)) (lf 9076798002144061571270) (lf 3522861) (lf 14362001452))) (node (node (node (lf 13490135177) (lf 14496522328) (lf 13490135177) (lf 13490135177)) (lf 1007667) (lf 193520556802136) (lf 3219847)) (node (node (lf 99516339658901) (lf 8707908114877520871436) (lf 99516339658901) (lf 99516339658901)) (lf 118210990497927) (lf 15638241481) (lf 7526983234382605828120)) (node (node (lf 221203) (lf 130857722298476) (lf 221203) (lf 221203)) (lf 12322920488879339945998) (lf 17249001711) (lf 112160655638556)) (node (node (lf 16308936883) (lf 9003056061838852423768) (lf 16308936883) (lf 16308936883)) (lf 5973385289) (lf 3375425) (lf 963882476215304238)))) (node (node (node (node (lf 2483101701) (lf 100060793143350) (lf 2483101701) (lf 2483101701)) (lf 9002839869819446395028) (lf 778333) (lf 3440975)) (node (node (lf 13758472325) (lf 129756331729004) (lf 13758472325) (lf 13758472325)) (lf 4362592303) (lf 1925351) (lf 10603749406)) (node (node (lf 100615582834835) (lf 1098992668354969622) (lf 100615582834835) (lf 100615582834835)) (lf 119310502125765) (lf 7449927727) (lf 918817891968090136)) (node (node (lf 86441664369572064459407374) (lf 936857586492817464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 117112149942421) (lf 3293449) (lf 954849988058808350))) (node (node (node (lf 1543577607) (lf 15033172032) (lf 1543577607) (lf 1543577607)) (lf 9076653869361651826838) (lf 6510321741) (lf 3473755)) (node (node (lf 14026924169) (lf 936839991085285384) (lf 14026924169) (lf 14026924169)) (lf 614467) (lf 16443580645) (lf 5235015715)) (node (node (lf 1253401) (lf 129754720993336) (lf 1253401) (lf 1253401)) (lf 8560262142083443753096) (lf 134706416615604) (lf 711654507326717980)) (node (node (lf 1368103) (lf 1153030369411907652) (lf 1368103) (lf 1368103)) (lf 103367511432038939215151126) (lf 3473695) (lf 12080021548))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416622745) (lf 6375989279) (lf 3408241)) (node (node (lf 29139004497941) (lf 1098992667415445512) (lf 29139004497941) (lf 29139004497941)) (lf 125907840311429) (lf 16577798375) (lf 14362001475)) (node (node (lf 101715094446217) (lf 15570960488) (lf 101715094446217) (lf 101715094446217)) (lf 130306155323589) (lf 7986815065) (lf 963856087935991836)) (node (node (lf 15637880969) (lf 8560262136579375169606) (lf 15637880969) (lf 15637880969)) (lf 1777753) (lf 3522863) (lf 918834384642424878))) (node (node (node (lf 9597722763) (lf 15838699628) (lf 9597722763) (lf 9597722763)) (lf 1548459) (lf 123709890961617) (lf 83567380529176)) (node (node (lf 117110136316053) (lf 8560172033800502018062) (lf 117110136316053) (lf 117110136316053)) (lf 8486466154191170060422) (lf 15906726091) (lf 900803493190008856)) (node (node (lf 1269899) (lf 135255903092846) (lf 1269899) (lf 1269899)) (lf 15101206733) (lf 140753998954686) (lf 116558702215196)) (node (node (lf 1482805) (lf 1153055660864077932) (lf 1482805) (lf 1482805)) (lf 6510288921) (lf 3506497) (lf 14227767342))))) (node (node (node (node (node (lf 1138821) (lf 900818886352961588) (lf 1138821) (lf 1138821)) (lf 64325255864357) (lf 123709622509769) (lf 3162439)) (node (node (lf 13624500363) (lf 114361558327352) (lf 13624500363) (lf 13624500363)) (lf 1548349) (lf 1153045214564942040) (lf 13087473688)) (node (node (lf 7822230218758660702340) (lf 17181081620) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 40136939708425) (lf 7315693613) (lf 900803493190025240)) (node (node (lf 121506572181645) (lf 8707610890496253411364) (lf 121506572181645) (lf 121506572181645)) (lf 14430150867) (lf 3187075) (lf 10603577374))) (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 65424767508519) (lf 1827037) (lf 3424597)) (node (node (lf 25840603750411) (lf 8559919828922833928200) (lf 25840603750411) (lf 25840603750411)) (lf 12819292319) (lf 1925315) (lf 1335340)) (node (node (lf 100615582834823) (lf 13959987236) (lf 100615582834823) (lf 100615582834823)) (lf 128107668906183) (lf 24696963180) (lf 7896107267041817853976)) (node (node (lf 8191210140077751713934) (lf 1098992670636671032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 134704470204565) (lf 3277077) (lf 112160789856286))) (node (node (node (lf 4764852231) (lf 954875276826361932) (lf 4764852231) (lf 4764852231)) (lf 3825655861) (lf 15101305045) (lf 3408225)) (node (node (lf 114358739894408) (lf 936856483759947784) (lf 114358739894408) (lf 114358739894408)) (lf 1728707) (lf 16443547845) (lf 13422362691)) (node (node (lf 48929945346057) (lf 108864805060676) (lf 48929945346057) (lf 48929945346057)) (lf 1053954476615417994) (lf 7986896983) (lf 810733698323677212)) (node (node (lf 1035927981061849222) (lf 1107999870696734788) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122610110881991) (lf 3260709) (lf 524332))) (node (node (node (lf 1188989885655097348) (lf 12349038648) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 499739) (lf 14967038111) (lf 3408249)) (node (node (lf 83418980840614172431630340) (lf 1153051256106614792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8412670172895966150788) (lf 16577781959) (lf 6715317487938654404632)) (node (node (lf 972861642219094152) (lf 127557845188696) (lf 972861642219094152) (lf 972861642219094152)) (lf 8707854109071898132620) (lf 7047159865) (lf 100066027552796)) (node (node (lf 11068532865973856059404) (lf 1153049061244076102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510288983) (lf 3424567) (lf 5235015726)))) (node (node (node (node (lf 1204359) (lf 7896125296833490157620) (lf 1204359) (lf 1204359)) (lf 103916265447573) (lf 123709622493337) (lf 3457353)) (node (node (lf 42333143932939) (lf 972885282054144068) (lf 42333143932939) (lf 42333143932939)) (lf 4094074925) (lf 843877) (lf 954870333855924252)) (node (node (lf 47830836387863) (lf 8560262109091584475156) (lf 47830836387863) (lf 47830836387863)) (lf 57730333745221) (lf 130307833233612) (lf 10200924184)) (node (node (lf 990895282651873420) (lf 8707745999584586399782) (lf 990895282651873420) (lf 990895282651873420)) (lf 1744981) (lf 3293443) (lf 810734799580200990))) (node (node (node (lf 10000375941) (lf 112155421147200) (lf 10000375941) (lf 10000375941)) (lf 101717107957911) (lf 1827027) (lf 3424599)) (node (node (lf 9961593105863866925062) (lf 936831194992132104) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1441187619047702584) (lf 7047258181) (lf 1335342)) (node (node (lf 118208171532435) (lf 13960003622) (lf 118208171532435) (lf 118208171532435)) (lf 128107668906181) (lf 16577880275) (lf 963853888912998424)) (node (node (lf 1368227) (lf 9003056044246666379320) (lf 1368227) (lf 1368227)) (lf 9002984002601856041108) (lf 3375389) (lf 116558836432926))) (node (node (node (lf 13355786375) (lf 117661435084876) (lf 13355786375) (lf 13355786375)) (lf 35737953542169) (lf 14832803997) (lf 3514795)) (node (node (lf 12013707411) (lf 936857583271591944) (lf 12013707411) (lf 12013707411)) (lf 97926681079912863791333380) (lf 7047274567) (lf 13690830915)) (node (node (lf 48932092846101) (lf 17181474884) (lf 48932092846101) (lf 48932092846101)) (lf 12249052438445024641036) (lf 16577781975) (lf 963856087935975452)) (node (node (lf 1368201) (lf 8781695121958818873412) (lf 1368201) (lf 1368201)) (lf 135804250415255) (lf 3227943) (lf 639020))) (node (node (node (lf 10268778629) (lf 13288562758) (lf 10268778629) (lf 10268778629)) (lf 1007679) (lf 1585320401457348696) (lf 3506553)) (node (node (lf 99516339626131) (lf 936849886958518284) (lf 99516339626131) (lf 99516339626131)) (lf 98531217785703672605851654) (lf 860263) (lf 6641539518842936737816)) (node (node (lf 972878684850651272) (lf 129757942218856) (lf 972878684850651272) (lf 972878684850651272)) (lf 12322920488879339946054) (lf 1693417238545760312) (lf 900805692616146972)) (node (node (lf 3691421747) (lf 1099008065410072684) (lf 3691421747) (lf 3691421747)) (lf 53332287332425) (lf 3506491) (lf 918844280247222318)))) (node (node (node (node (lf 7158066364012550996100) (lf 117659824472116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 6936804533563976614036) (lf 1008925627905638552) (lf 3539277)) (node (node (lf 10537246859) (lf 1044943975603830854) (lf 10537246859) (lf 10537246859)) (lf 12685050012) (lf 1990885) (lf 878300893987373086)) (node (node (lf 47832447049751) (lf 7305658333195195957270) (lf 47832447049751) (lf 47832447049751)) (lf 12101532535098123534404) (lf 7449960527) (lf 98966247473176)) (node (node (lf 10551960965571011592206) (lf 8707746009480191049784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 102762089264516544363790356) (lf 3547567) (lf 819741997895434270))) (node (node (node (lf 13221798021) (lf 639040) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925158) (lf 999920077649821850) (lf 3359067)) (node (node (lf 1171597) (lf 135249057988616) (lf 1171597) (lf 1171597)) (lf 175926223011896) (lf 7852564517) (lf 107214598160438)) (node (node (lf 7895918115861830975622) (lf 13960151096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8560226109437932765320) (lf 7852564533) (lf 117657945423896)) (node (node (lf 10773348927598900822020) (lf 7969885260326791331908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 48934106488855) (lf 3522845) (lf 4295344172))) (node (node (node (lf 11208417415) (lf 15033172046) (lf 11208417415) (lf 11208417415)) (lf 12416639157) (lf 6510338079) (lf 3342691)) (node (node (lf 7748434236364146507923) (lf 972891877848842248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111478853765) (lf 7986798631) (lf 963886881576763476)) (node (node (lf 119307280507029) (lf 135253218738246) (lf 119307280507029) (lf 119307280507029)) (lf 114912724082885) (lf 7986913385) (lf 900805692213280796)) (node (node (lf 1515657) (lf 1071971073811923014) (lf 1515657) (lf 1515657)) (lf 8191327264458147414166) (lf 3359023) (lf 15033172012))) (node (node (node (lf 1646729) (lf 15570526312) (lf 1646729) (lf 1646729)) (lf 94905178124558540946620442) (lf 123710025179345) (lf 3416479)) (node (node (lf 117108525703317) (lf 101164599672846) (lf 117108525703317) (lf 117108525703317)) (lf 1035945575462789314) (lf 128108541542600) (lf 711652309242986520)) (node (node (lf 1286299) (lf 134156257230956) (lf 1286299) (lf 1286299)) (lf 12322920488879339913230) (lf 17249001663) (lf 954848888547295260)) (node (node (lf 12282388627) (lf 9003074076237361938520) (lf 12282388627) (lf 12282388627)) (lf 48933972287513) (lf 3408193) (lf 13690830894)))) (node (node (node (node (lf 4630585349) (lf 12214337590) (lf 4630585349) (lf 4630585349)) (lf 9002857885867424645268) (lf 761939) (lf 3457359)) (node (node (lf 13758603405) (lf 134154378182683) (lf 13758603405) (lf 13758603405)) (lf 4362592287) (lf 1990887) (lf 13087522846)) (node (node (lf 118207768879251) (lf 8560262110191096102934) (lf 118207768879251) (lf 118207768879251)) (lf 128106595147973) (lf 7449731119) (lf 83568118726680)) (node (node (lf 855771350710796430) (lf 9002902921859335503928) (lf 855771350710796430) (lf 855771350710796430)) (lf 134704738771141) (lf 3326217) (lf 10603724830))) (node (node (node (lf 2617319431) (lf 13422411848) (lf 2617319431) (lf 2617319431)) (lf 9076653868811560468630) (lf 6510321693) (lf 3490139)) (node (node (lf 1712271) (lf 936849886690082824) (lf 1712271) (lf 1712271)) (lf 680003) (lf 15638241477) (lf 524323)) (node (node (lf 13745439023113) (lf 130854232637496) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 134706416484532) (lf 711654508266242076)) (node (node (lf 10846928735012479320070) (lf 972891881875374148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 103367511432038939215052822) (lf 3490079) (lf 954863182198259756))) (node (node (node (lf 1188963496369373188) (lf 9396248588) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 101717040857240) (lf 15101321431) (lf 3457393)) (node (node (lf 46731190542357) (lf 1107999866670202888) (lf 46731190542357) (lf 46731190542357)) (lf 8412670172896167502018) (lf 15638257863) (lf 14362894422)) (node (node (lf 119307280490633) (lf 15839395948) (lf 119307280490633) (lf 119307280490633)) (lf 114912724033677) (lf 7986815033) (lf 10469359644)) (node (node (lf 1044936279761125512) (lf 8707836089169320017990) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 53332287348821) (lf 3391797) (lf 100060793061422))) (node (node (node (lf 11476770955) (lf 16509747227) (lf 11476770955) (lf 11476770955)) (lf 1548443) (lf 141302345474265) (lf 83568118751256)) (node (node (lf 99516339626117) (lf 101165002326036) (lf 99516339626117) (lf 99516339626117)) (lf 1035945575395639430) (lf 16040943819) (lf 83568118562840)) (node (node (lf 1286173) (lf 17181818990) (lf 1286173) (lf 1286173)) (lf 15101206729) (lf 140753462083774) (lf 117658213859356)) (node (lf 31339638579237) (lf 5973286937) (lf 3522881) (lf 14362001454))))))
set_option maxRecDepth 524288 in
private def p17339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1612248c657092118e632a8490884b190421246378c7610922f6c63d0849169631b84248b1b18e421242778bda09da065c5a50195000e2c680028b0b1614001458f8b1e000a2c8c59100052ae62618ab8959b129428645a982ee16a2305c4e305ed011e023860a9567112c5474a7f88022aca539c04d1599087e161821e838f06bc0e34023896a008a06ac2c701a926ce02689b294d305e453f458b88ba29ca17cc2c10b15078e02c82f882f70b0453440d782f6035a0d8c1b103c50d1e1628346831305dc0c4418b82ee062a0c8c177032106ee0d681ba85c30b0417042e785820b9a17ec2c305f907ee0d981fa871b0b1c1c641a182f206820d3c179034d067e0bc819e85c70b0417142df85820b7a568c4e715a129de1548a769483016c5204a5b8582296a56fc35f05c52b761c383d495b7046c00b4abf8162005a31fc0cd157d0c861908a4e8bdf109413b85ef0c7d1996187866495b3138c52745ef8c9e17ba1e5c4e707952b5e32386258cee1892332c2b9095e199256aca3505590e9615d8ad484ff0e9413f4ac7835607a40e042d185720b420e1c1ab03852a660d5860b03d22b1a02bc057035e08cc54c414d803605340314ad5876e0bc2569c081086d0c9e02c832695a30b0c02c83d305f92af61cf8418956f12fc1d08ab68bd719e42f58276951b12fc546422789be089a55ac521094a1552305c4d306da0bba1d9c4a50a4108961128acc875f0ebc21483b285cb0b0417245a9889e062a287c4950a4113ee33985a8864f137c16183271569135e55e860a844f12fc5684067835600fc26b822680cb13ec287400180ca00040334ad1863e13da567c2b9003e0b42564c4fb0a412ade1608ac88ceb2adc28546038cea180a564c03515912b360d584d903852b2e15584690af92b2619782e4958f182c55e81c0958b0aac561c46903452b060028011098e0e7c1724abf8426041a55ec6430ba10f261e48abb878a10da55cc50d156f129429d4a4980b62922541c405142f0e1c1ec466587260b42016c4c7073e00b22cec2c1142d08f6321859c847708ec140823c8b9f06a454145a38b9e19942d14ab5879a0bf217dc005026d0bde16182f6843f015417d421d843e09ec10e4ab3888e2ac622f8484955f049423383d8955b03dc22783ac87970f2c17b437986f214fa555c32b097e13da554c80b154f0a2414587bc954b0aa42be48ff954a23fc0a68938954b052c0a889028a870a7c22b8a7a8a7f111c20684848a27150c24b853e8a23144c24a85108ba719842e94aa38a7220e22eac6010ba90e760f081ec84ff0e7421b41a584fe09e423181a4891b123454f41c7854e071a550c44b153f11842424a9d819a04da0dac4c51479008e0d4802303ca06d2518c179146210da54dc1af153313a40e3448d8582111c22482e689171234213848a8be309dc30085f08bcf19ac2f3418f82ee063a547c463090927e60208a8e844f089c0e149b389b20bbe15d82ee935b26cc2b28563135926ce4d9856713f12a5e15d804d05e12a562e5859881ab03541e2838c952701842e2c5c50ceb19d42cd4a91873610da547c2bb05de0184303c6070ce61662313c66b0c4d00b61608331005a0b92546c32f09ed2a2e13b85f50cf217aa334c29d0561164e2c98668859f0ae41674a898ce6181a543c1a903692a1626d84f6950708142588027036d2a06066810494ff049423381a694fb11a4155857e943b0a9c50e4a7b94de11ba53cc44d05a60d8a53bc4650aa615f253ac173054604340cc4a7382e60a94056819a94e311c4537c2b306ab193432785fc834705e40d1435186a210841aa4a6d877a29ae31785ba8b1700d417045898006162c2c442ff80b20bfa2d5c66b0b550bfe16183d309ce0bfa534c4bf05bd299e25881b494cb11341b34a6383e208da530c035020d0be616182f894bf0e1c21b4a5d863e295a52dc4cb006e0b8a52cc6750b890be61e6832305f1295e26f8a4e811305f40444a5585860be2527c2c305f529261618a4e8b2f170423885970ca116e652485b894a70dc4528c5950b7913960e384e509d21602527c4eb05f529360d781c694970de4242461988aa10fc1b884710c32292633c864481e304040788016948f03b407d8016831b113c0c64a45889a0eaa521c2c305fd29060d784eb038d196633c86188b4f19642d345e18b2e178251fc6750c0518ae33c862a8c3f16c432345958b2a187a319c64f0c6518be2c9862e947b13ec2864a3b89ba13da32fc5950cbd28e60d881b3050928de14d8a22946b17dc2d8c6770b6128ce14587c8946303540d145df8bee19dc2ef4a2f858a0b1c21b4a2d87c60e141cc4a2b870a0ef2514c29501ea0ad2513c18f03160a540834a2583da09c41164a2383de08b2510c25b02d9287e07e816e943b05e409181a2943724e40ec8966943312f427b4a17898e0b92329c5c30b9719cc2e545ff8b2e17fa2eec5970bb9161e2c386530921285612d806d024e05b22ecc6610bb1175e33c85d69427033400b4a1182f20692507c387075928360dc81de941717d4504c6790b7116fe32785be940f09ac0f34a0588aa11c20c6c17701ee063215bc4a5093a05e40d181250246155215ac1770319098615b82610569280e0b8843f051a0602500c17308ae0a7c0cc49ff80f205ba23ac51f0a5111ce23a841d08e5) (ReplayFast.packedGroup 6 0x6425d9c44f17652e5628a8528970b0a7c0cd4b7f8bfe0aca5adc2550561157e14a855e969f045c22d819886c310cc1b04b178a2a07aa586c29505692c0e0bb8b7e8ccb0c3c3324af9896e2e52177c04105dd19ae1548b4e86d70e1c5ad40dd85220372117c31506d5034e069822e82eb0fec33540cb82ea032a4d6c2931709190e0148af8809b0134586455f889e2c5a2aec05916050f2e16183ca8aaf26b42ab855f0aba26aa1d3c4c7074d016e02d8642977310f42384b85888a2e125dbc445056228d45c24bb5887e0a441fe846f0c3e2d825d9c2b5031e01f40784aa588c22a925d8c09f16b92ebe0868a00975b160c53e4bab88a610fc2374ba984aa0982536ca6d03312e9e14a818c974b116c087819897470fa42394ba1868211042124b9f806a09fc5984b9d88a2063a0e3c1c7034509ce13a82730bd92e6e13482670bd92dde22c838516ee0eea330c03f0cc10e9e01a83a6908700a425c82d08ceb0ffc1fe83ed1085130e2618674972b08240db4b93898a2e525c7c0510169139602684e4950f00a425c8a8689f70cac5c741198b8613ec08c4a93895e0b3a1edc55307b5228e18d8b8e912f1384290414d8c0605322e3c4b70412171a2e2c5c50b9d22562638b9285df0c1c177489395262a1a447c0530169223650582b08c0f174c2fd43b7828e0edc303486d911a21b4182830f1129223644688930612223a436c8a3112d21a6436886891470c0c4514b9386522e4a5ccc4dd0b0108560198214972f166c02f4b91898a2e425cac32906ba2e4e1cf82de97230d7403242f180820bc25c7c4c506ba0b8a587cb0f004521de1918ad890db21b41828876971b120c1c04aab89b62aaa5c5c45716d52e261468b87853e0ac25c2c093030505ae07e825d02d52e0e2f385f8970313fc21b4b7f889e021421b4b61887e0372099c12f0266005a10ac21516c12df61538467026a068a5bdc33d066a137c5214b79854e048c0cf4b7786e22dd62ca863096e7119c09281a296e30a9c098819e96df187c2384b6d8b7211ca5b5c19b16d316e42374b5b880a2d6a5b3c9c111b20c1c4ea4b65870a0f941cc4b6385162d125b0c4c903752d7e232857c96bb03dc2d44b4b852a2d2a5a7c553169d2016128824b10092d6e07b83aa964b09445924b5985160aba5abc44b14512d5604f818a96a7117c204848496a3117c2434b4f825608e25a6c461090d2d2e07a8188969302b42eec1ed0bba0dd2297c52f0719033e29880ce8b7f07b42df85da9177111c45d4b4788760fc42364b4583c2079a5a1c34106a52d060398b3f84ba05ba59ec07302c92cee1c283e307792ce608583bc966f0df42248484966b10c41b34b3386c62cc626282e48c53152c0df45e18bc218a2597c4c705c50e261c480d6965b16dc3144b2b8bfe19c20cec45d015a0672594c65f0a512c9e1c383d6964b14e42b54b2388be10242434b2186820dd258fc67706cd2c762318a1c96370f9c2394b1989ce0bda06ec0dd0301142e25d850b093a13da58bc10305692c5617483be9627044411645eb83de17aa45dc45f1175245e2078447090d22ee20084868bbb177431148ad868e10da1d1c3a30a2522ae225818e8097016452a4049922e0124026804b1155012648b88bb009222b248bc03d007e010448b4607807e0c2c26c80630c0e0bc2588c03b00bd2c3e2e28000830f00bc0848177030e10da509c05114252c3626c81c0819f033c0fd4b0180aa2b62332c01b029a180c33243b3893e0eca1c9c01b06220e4a265c4cb16012c2e01882e0806f132c01b82e6961314040d84b07803e018a582c01900760182108c0cd0422041a581c3cd063a190a580c03705c90f061e383c1086d171e2e381b695ff12fc195863a8b3b00d42ce463b806218ea57ec3530c2b18542f64a5d80b6297257bc20715ed2bee02c8a5695f312e4167432589be0c9257bc4b7036d2bd60f882388b8f171c07345a189aa0702192c325043d02562d080948c6f189c31b4af3823e035a217c42f09090e4e1c982d095e3296412381b695df00a40db4aed8442070a2e3c5a70b8d2bae07a829508a20ad2100c59b0b3229642e581b7150e07040e1828f0402078415082770bcb1794116436b807e05321b2c36508560daa55fc0cd157e2a721d2c04b07492ba6237858d0c8d2b9e0668a60874f0e9c1734ae5893a142a03fc50100fe06c2571c4db15912b86154828495bf16c4501427d84fa063a117c22f02712a662718a4294cf0aac51bc4691421289e08882f08e4f07cc06b467988d2068233bc431090919ce2e084248b3b0e9c2ce466b87ce0ff4393466189a2070226bc4d714e5195e04b80168cab118c508464f88960a540c7464d8896062a321c4eb05f9190626f82fc8c7b05dc51344e589a62a620d7c1af09c918ee1608ade844b013411246018352299a0c0c171030106560b98194833705cc0cd41b7835206da0c1c171030506160b88184837f090c51b419d82e606720ccc1730331065e0b98196835706ac0df42f185760bc20e0c1ab038117a630085e88b8318042e045b78c0216da310c64f0c9917ce32786208b5b193c2d645918be616422cfc5f30b3d163e321858e8c2b198430a460f8cc2183a306c66b0c19163633b858c84ef19dc13b40cb8cee032a309c6770c25169633c85a48bc719e42f145858ce6)) (q (ReplayFast.packedGroup 6 0x232603988c8937b0b044de8303061227424dec2c3058226f418789e6937f112c24349b993722fe44b349b9937e232416084ed137126fe16184f117f227724dcc0c5137e0c144f448c985820b0c4648bf9136f26dc1858315062226e2470c3030612232a35ac6db0a721ad2464c2c105860c0425084991192315427b88e0919312642508301058623241818c029193126425083010582232416188c5061213dc46548d3861e234a601c30f09ee234a2dcc457054616e2567c4a109560494601447b85862fe456742c5858a0b1c23d8481086d2fe618084a1093213da442c31317f121c6442887112ca189e23f8479145d16ce2d98627072d2ffe12a86688daf0f9c36b48858906221423ec47708fa28ba513c5cb1512289c0e148938082007444944b3870e2ffc593402589660092567c95b12ba0c244a8481b888e1212167c02905a1009601282ce8423010400d814b00c500ce0198210900f12bc1898ace815f00fc1b680ae900b201440d8247100d135e26b8908991b03340ab8138859f0d2c1674b0786262c1a645c3cd0095086e06f821b17f5322614e82b304ca07b2643c29f08ae29c22dfc0ad0b7d303e1258c0e990b027c1b240af80f607a40574c838032018254bc01d00c1242626c8a968b0f134c2c34209841224225e8cbd114053206224848698ff016c11a4c7d889a0ea2605c00f181531ee1fe8472821b04341518c40941f111c2008a0e98f30ac463bc35508e531d612182ae98e718cc3374c7192ba254426f82f698df08b413182ae982f0a2460b4c6d88a60f9c2374c65852206025f4c28d18c92f6e12e8be895f303b45ed4027804e2be25b0c29116c131ae00e89268403009c1004abf80a22afa17ec3cd05f931a621f869498cf0a4c0c14c6585261f1a631c00d000a028a0f9c0eb03e5318614f8ba485fb016417e45b98b7211c262fc64708e123464db88c911a2238210cc28104f2086262ec35504c1040e14a810298b70c4c4df4bb785262eda62ccbd50569315e04589c9851a060a4dbc9b713920c1c4ee4c55936e2324468c30511a126de1868313136d314e21d86da83e70e2c0f94a5b94b60b7c17c84c704392da621d88388f5b282c5e346cd87ce0fc43d644e9887a10ec36641c789d2015c0e3409d813a005a579c1f1055208d20f9c1f315e5065e22b8b69032d314614f82b2989f10fc21e8774989b06441558ad10345312e21f843b0ef92f7e5ef89a4979b00bc5e64c498b6226b2623c9d313d20c3446b4c45924a079449e44c5898a0b7a0fcc2a90a9a07e201cc0f90071310e146828b0ea11cce1fe87328b7316e40cc4c4188ae2da40cc473387ce0fc43994ae183e22b825f6ca0917d930fe21e87a6987b0a2c3534bc9887a20c251cc29502ee28e45e482849877127c249853a8df30ff41f886f898730fc43d74b9d813e2e7261bc457053e129623885b9033507d614a8177094a2ef40fa472187fa1c8261ac88d033530ce14e8bc70f052f5e21e843b10991c861f8872096d7115c14f8b6a842f085c5eb4bbf801a2efa618c4ab0942155251ac9ad146a2f1a2a0c4ab09321502067c0cf05090dae227836a985f113c1d54c2d84be2512298c53103f5028622880f3014130ae2338a1684170a2410540a18142062a5b2c0e116c909de0f0828f04ed30a60e8823a984f09441304c25883a060228ec51d09de14a22b5c54b07c615aa611c24504590d66226843706b20ec22f5c2a10bd508de2a98a8283f307e411b4c2185d2267260fc24f15aa03725f7c2a917dd307629a85370921306e0728539041530661f18b24834f0a9c0d3421b843616ca60bc2510561305604182848b2329f456582b7112d038e06d80e30b21304e522843314f13046148844301ca0602607c29b05612d3e1518b4e981b124c29e4c0b800a0412604c2f30675130626084bd0439301e252849d0aa9100e2018387148b0b4c52246718bd219c2602c49d0a192c26098812d002d297e2268a5e8107020c5844b6396c62f1a589c54b16252f1e14582b2962f06f458b44c98b76086e2d58152842f085c264821a8b7f07842df45b5978e0a120f3c5b503cd2fa607c8be8847307c411c4c038aaa06420d3c467026a069a2dfc51f0b7d30060f8866a97ff109c1d54b9989b62e62536c45b14d92fee2218bfa97fb110c1468bfb81be06025fcc305119d2fde0d1805114212fd61c6843697e70e345c04a2b87ca28aa11cc1350471040e227810297e30a6c12482b080a711a41558052944b11a453e8acb0346284428a8545021602945124bef8aa616025f6c5f504c12fae278856e96c7181c5b14b398a8a2ce25f4c1b904392f9e0ad81a297cb13c42954be38bf60ab25f0c34105d22dda1b4c42908660da20d9c1b317912f7e1a58994966b109c59a4bdd887228a256dc12115b528de15580a5146d06be22d81ae97b7046c1c445d3880a0e1c55645b58ba616d22f9c5f30bf92f662348a1c97af14ec10d4bd581de03fc00b4bd3941606525e8ca35056506be1598a0b0335014e0d78053146d2f3e249850e979b03ac00b4bcb834628c409c4bc983e6005a594cb290bf516fe2c582a50b7d2f1e1a1834503612f1651a826083eb07d41424bc3892e124c2aa4bc1911a29d25dfc0130271194e32981b6977b020c0d84bbb9596225c53e419188d20aac2c041038206) (ReplayFast.packedGroup 6 0x17dc50485b11402050c0c0424f8512093a072c0e50d29238618588e08bcf00fc6414237825608da0aac4010bcd0276223809c806705540194a258542289255dcbf717952a5e14e8b628b770a542dd4a8b849a2c4a523c469189928e62c18a7680172b0c0058a66883b0a7420e842106ea1774311826516fd2326464846e8d231a443224a3186fe104c547420b848607bc1054a23851a2f42509c38d115927e6278887093ef10fc50249b1851a11140c049a98b161aba4d2c44906fa2a7a430c37d10c125fe23181a292cb101c24548fb88aa11ba462c5fd0c4211c2264c3ed099122560f08a8a911b0fcc313487185622cac2b6486986fe14fa430c449163d132622d810f09911b8e0b9845d06822bf236fc291183d156e0f78c228ab3156c4d485591361156e2ad856113ed1b6e47088c48daf045c123854b0546288a364c88d03311aee00680050d750dde22c82e906ed1b1608783e91881065608581948d77118c29d80b303411ade1f4846e801702c400546b588a6189a355c3e91755086e1fc825504351a7e164834c8d332824500469788c6195400581a289930a7c26481988d2328242c5468f851a095456a8bfa8d1b112c5a64399888603941cc468b80fa00bc005468994221a1e13c818e8c0704fc1d842cf89720ec430182ce8caf015452a40198076006402f4627887611ba2f3c45f15b91746224837d0911002e0058a128b77002c62c41b3801606ca2c3c00b147115ee0058bcc8a83002c5ea453d80162c2229dc00b15b513ae0058bb28267002c09944e98016291a078c00b01e112ce0058abe895b002c25640178016005a255c2bb0b0d0e4e268803f003a0e4c0e184ab049a018a255c4b115e2166a1c9c03f096200742e685d114b208f40db825300c50c8614e85d917c5013e0278320829b05341c944a782b60ca444a8abd06b60d5c1e444998742055c57343db874229821d8c01d007a018a1d4c8110a121ef21b6c45517690bf601f8a9685f713ac17e42c781a228c413c82b4858305e42258ab31576068a127c24f13cd02761c3840107510266005809901390776005809b0cad06fe00482fa80f326942ad89ee80170ec434f80790dc6115c362829f03ba002c00ac43f051a29ea005c00b05821b1451686888017002c1b68015084e28a403c85410b061ad44c14015837e01e4253858300290b0603c86e303ba31da0dfc1bf0d8a092c24c41bf83ba01e43718465001606fc20282c1058e1b145b583db0d6e02b4355449988ca002c0df840505820b1c0ee80790dc6115c23786510bfe098436242c780160f6c0ee80790dc60ec436286990496317423942c38bfe09820dfc46500160f6c0ee80790dc60ec436282c3058e0f541eb8545021606fc16084990d320a6c12584730943191432885e30bfe31ba24cc1dd00f21b8c1ca86c4858301e437184e90db61a3a0dfc2c7058611941eb810b03ba01e437183b10d8a0b040df83ab08721a7c1cac29f188106fe16382c308ca0f5c0ee800b07621b1407e8155037e24e4128869683bb0ec434f83dd00f21b8c00584990dae077425080f70965077603c86e309321b5c22b86c5087e077406c8b6f140507761ee80790dc607741ca44a180f21b8c1f38690893301e4371845707ba1b1416182c708ca0f5c0858a011412191424c8c6908e1126603c86e300160b0425041bf80f21b8c36282c7058611941eb810b1402282432285bb0bce0f542a2800b07b6115c1608499037e12861b58c5308e1126603c86e30d8a0b1c161846507ae042c5008a090c8a115c21f8470837f1b1434581bf0d1911f61468c0e87631aec005436d8abe002c24c84ab0a7a0ec203cc87100f10cce62e8c7a860b2b7c32341378512093c158407788c215ea008c61f17f5002e00586c900221b8c03c84a10016126427b82c305820c14434847c802311ac008858306650046364800b80ee002c2c1836c80170dfc03c8407081a1264255853b00221184244844b001500562bf857b055230c2008c0790c4e00540088179026e1a1c34f86df10c1134e154857e86db0c0425382c3058225fc4a789591172134c00f89f912ca0db405f88fa945f0ff45174975926225f40f488f89253188463d4395893212ac16083948daf0fc436b48eb91d624a40f289748017002c4c143b185820b1c07b83b0945f0b145b04a2d853e2f1a50ec1bb03bd129e25384a10a41279e6308a0b170d1b7e08786de860b0b0c160894912a20c144ae49d1887e0a34643433385820ccc4a7468f887e10ec34749bd861a231a4dcc64508d9241e174836e91930d54158486d9892191a1edc46505860b1c09583da8db705dc2288a2e8d77129c2508469055628740d18521159d1a56221853914590e666088b2d07311a0e0fd8c148207027c08144b385820b1c61743b1889e0ec223dc2ab16e50ebe2288b54872b14f41d74333858625645fc830512e50b1630f847280170b044a780150016041436d8395120d077636281dd07e21b6a0eec2c305820ff41f386870dbe0dac07e84b3024a04ac34a810b0d3e1aec1468a011416303a03cc2c50942126416182c1066613dc19a81dd00f224dc36282550d0d0cce16284a109320dfc27b42c585860b04162837f06650b1636483010942126427b89b9058211ec34182c310da0b144de4683937223241fd83ff0d05))) (q (q (ReplayFast.packedGroup 6 0x17f201dc4a90946126c0d686d30a42299c357850d0d4e02dc28f88ea8067035421b402d8b0625ea013c4071561009606480430b09006e012801b129a009c4b889630626031445b402592c600b445b803312ae010400d894d003e018401389710066255c267801b005a253445b801f10fe220c2cd8599147e2a244038a93007a0bc42208341070a11642f6865f017e030c47c88ed008e00942934033806602fc47c403380660c8c4b5802712e2006c4a6802d116e007c2b1898100c6201c549838f069200ec2cd8a590ace250c26189790a121804561403b805a22dc01389710036253401d8665120a2c1458388ed027a05440a3802f128618fc48a4063805a22dc01389710036253401d86050b3e2c1c0a8894303a6073449582fd126100f626782ee8067258c01688b70066009c4b8801b129a007c51f8a930692201c1c7803d12d6158c4c084c3020900f601688b70066009c4b8801b129a007c51f8a9306922e344c240338b9a166c01688b7003625340138971095e00cc4b585630ace26044a18ad5007a2c1c0a6813d120a084c0e6825f15da24c201ec03f0d0d00ce2cd801b129a00b445b801f130a00cc09e8063007e00f40208931122a0bec4ab40338b36006c4a6802d116e007c013897109de00cc4ab89630906106c1e68915007a0182019c609005a22dc17883b50836120c4b1402d818a258a013c02d004e07644a1402795820744498803f0036253400f887f110612e401380330b36166451f8a590b962a243218843150e06dc57b844103fe080c4b180d1064a255c0268a73121226cc0f0822302330e1422c83410bdd03464c084bd0036253432183490b9607440688065020b25e4012822e81a324c44be89750b4100ce0e88931007e006c4a68027003e0182013c01b129a007c18083070622255c4b584df12c60c9c192891511f20514588859b14b22bdc548401b804e25c400d802d83b622da013c01b116e0814013401b803624ac01681d512e1006e00d802d12e22adc4b5803312ae0c7c52e893115f624540a380d1076e295a068c01b005a25c4019895714ba0c7c2ce8981003a258c24781d9040e250a019c01b005a25c455b896b061600d44b18aff09f623b44bc84b503ca224a016c01b004e04144b180270602006c194835f06ba25ac4768979005a24ac587813d028e052c48a402d805a0344498402d804e0c0400d84d1027e00b42cd859914b22a2408c82d312c60ca418d835f06ba25ac4ab88ed12f20e940118915006624aa08cc027003604161d389810ac60462016c03f004e0c0400d802d12560074031813d12c60ca44b58147122a04140a5c0cd006a0b4c1af835b0c7a2a02016c0270602179c47683c700360e9c01b802d130104fe01383010036250c1c9892b0aca08544c040d18396250c06886aa823321dc4b54105874e0cb2068c877004f006c2ce89810aca006c2ce8981004e24ac265802d874200b2013c9430d0e250c00d859d130200b40eb88b7007e1344082801b006a22040b083a105f22cc44bc8963004e0d7c1ab835b01a2033447681e9122a008c5878957144e170a082c01b1102075c45b8315061a25ac4ab896302c20e8401382f901a20d5c1ad81e8805b158c4b54027806a0e841ed82f9020a083c1af835b031d006e0138943029625c455e813f0232255c01389430036052c4b88905005a0e7c45b84cb061a08442e2892a827f21dc00d4119804e250c00d814b12e20c7408c892b09960e7c55e41198036009c4a1814b12e2046455f88b6823304640138943029625c409f893104020e4a09fc01b063a292208cc0271286006c0a58971120a133c268895712620c740e4855d00b6073c4958915076a22dc52085cf007a04fc06482210231009e0a5897115aa1a1c48281d312560f040eb88b7094e009c4c044a78b8e00c447681d312560f040eb88b70036241444088a30c06258c25389149147006c1cf859b14b2008c55c89788b8f074c49583c103ae22dc00d85c71302131c1cf82e510ef0ca44b145c7920a009e01385c9047a0bf21e3c35f12c50f060e9892b0402075c45b42018602052c4b881bd003600fc186895712c60804002803110ee23b41e085c30b96070405f89748783006c4828027004626045c98978845f030c4764201914625e40a5897100362204100852312f90806271852105ee12541e383c080372b3c4a18ac3029625c4567894315aa25ac2e388b7120a006c43f888309622b6c498803f045e08042cd8599021629642e58167036e070c0fe822104bd2b6e56781cd12852b562688686959f052c35589709587074c4954687839a24c22e3c96b02961a1c4b8432d8ac62602102c32d12c5052e48285c712c62bfc0ec88ed128600840ed88b7029607540e8892b040a123e49888f900762bfc476805f0b36166452c85cb036e008c247897903822e444ba4ac183aa24aa2e3c0bf12c50ede0ed88b7003a12fc002805100aa24544ab83b712d60cbc55b8ac105ca24144c0838f027e03242e3414b82a2052c4b58ab712092afe0168abd8aca2602548ca1913011aae2b3896a8d0f075c2b389428b47001452a44158342067c213868687830b8c172835b06ae2a420f4c437078211dc20a41398012001409c40af83d202bc2d1804c8c3f2d8430f86aa8d2b0944464423788ca08da0a1c28d0bea) (ReplayFast.packedGroup 6 0x304a09fc5df041502061c382d3148a0cd407d80ed05ea005c04c834514f1013e349813f009e0fc436c404f827e013c1f386dc809f0c741ee832906d60b5c0278129023e005c1c3844f02ee119421b808116b90ca61fd86c6809f0dac07b846515062c9c0278166863b0ff434242b187fa0ac2005c2ab0015062e0c68b5d04f609e404d8097031504861d7809f08a202840748120863703d40f98b4b03a604a403481668573119c1c3844f02ee06843448ad302650ac61f88680827f0714370813f0d860ae436181c5056228e435c42b1853631dc158828b0d510ae6120824b04a2095435c86b318021a12133c4550da9084615c82bb10ea21ac437831d042213c4363413f827e1b7211cc2ab0aa608e20cfc2bf057a05cc22b8ae8825f0e2c09780ef0e4d04fe349831b06be071409f80f7031a2d7413d82790136025c0c5819f0d9e10f4370419f838a1b8434e84530d860ca435c819f03cb2cf4093c11d024e074a0cfc24104cd062e57c83a502a2067a09fc35f03ca04fc07980e903161a72191c3a50829062e1d28a66827f1b6434e813f0136025c1c9413f85760af40c58189027e109c13c810b142202945bb86d483cb0c6c1a6832303ca1aa2191c43b087a1b2a0f2c31b069a116c4dc845b02e60afc15e85a506460ae415d886b10de21d442f8037063a218c26281e510f90c8e15c82bb013621ac4378875063a0b8218dc35f038a11445d8809f1452063c1d780a104f609e43708323073104860c78279074a067c3448121063605421d2c0b30162005a1ccc00b0d390c8e22980d9076a0ae415d81730db20c8c435886f10ea0ca418e849902c231fc35c4329857e0aec194432385720afc15e843b06450e4e0a88ac486bf0d7c342437384da0a9c227819f142204b421881d304020c9a136c0b316e1099e15f82bd08de09b4322826904ce16921afc35f021e0bc434e426d857e0af4464826d04de2ba21afc34d05760afc22983bb0c5e1924239434f85f6299a1a6c1c50dc10c9e07885a8863710c410042fb81660d3a178c10b1589089e1be8a8e838b0714361421386860512108c2b90576089a0e2c1c505e21b3a0f8c47d0cf507160e283dd134907160f886110bfe07145d48684838b07c430885ff038a1aa41458b570d66094433486b083e30d3418d41c5838a042c15f82bb134a08440f882fb08121a7436e829f08b60c9c0cc4211863613c4230821305560d44108435b897e0d5e5cc84f686a3299c5808a4684230ae415d8953128e25545cc8a8c838b0d5c56282bf134a07140f886930db20c3435941c5958a26940e281f1881e100410841c586ae0c6c278821305f60d44120824b05720aec35c81f115e619ac0e2805b12a6251c546895486a32b141ab831b0d261a741468351170d0d5e1ab80630d650d5e354831b158a1a7414f825116b20d462fd860f06990d3e05880f1075d0d3615c82bb062d0cb60a5801705b60eaa194c117169e0c9e53583ba864b0b8c04e421f87ae139c10f42118d0a1b74108869c864718dc1cb431b84261b1a108c45b042229ac63042f185e20c6a18bc4f1062d0c6e34e831b05721a4c22583250646110436c86a90a120d44045818b05560404005432584261b1c35485090c2619745f2432385720af41a685090d510c6e19186b905521184146869d06360a74358432385360a3434e846105560c6e15d82bd14221ac436a80a50a3e0acc2f98372844f21ac437822710f10bc614f86d505e202b4358421384261a7423082ab14ce2b145fb80a50162042c193831b07ba104c36182bf05761b5435886dd0d0a1aa414e845904aa2d641dd86330bf90bee17d869286370dfc29f86c304260c9403a815116f600d44ff824106361ac414682bb057a19a42fa865906461b52193c46106fe14fc203847b064b0dfc36182130db20c6c34283f905f50c8e28f837285f71b6417d868486371a745598692826b04d42a98c2a861b14e41cc42fb85720afc22180df0b662ff2178c2bb057a1174529819a859f17fc51642c78c2a0d3a13ec37f004d08be225848484471124525421580ea059a109c22f0daa118410986dd06fe14fc1f186d88427085422e821302e60afc15d82bd06fe1214214843907ae042c361829f033221bc339421586fe084c11186d9042a121422586930d860a34361845d02e60ae415f82bd129221cc18f842512ba17fc2b38b86845f084c15c82bb12a6252c18d895a845703640b34223888e1184109837f0909085621c844114961b3a109c4130d0a101c36e83dd08b6084431a85c118c21b0a108c2bf0576043c1dd404f89ce013a102c2bd057e1632101c24b049a091c389420183a609f4044411981d2074a026c463035a068a00fc4d90972007c16783b10b36166451f8a590b962a243218a87036e29cc02682f105de110414781e103de08ac08c403b82ee0b1c21b400b8076002a0ffc03b0d1507a601d86ba83bb00ec34b41d38076077204cc03b0131073e01d85ba839700ec2bd41c9807615020d6c03b0a79054601d853a829b00ec2754133807604ca0a5c03b09d103c601d80f0828f00ec2594145807612b200bc03b002d04fe0c4818b04f2109c0d141058bfe2d6a068c44b16a502ee05d8a6680c70a545ce403b8d8200ec61e869b053e0acc2fa8a0913521b4a023c51f015a107461b403d9252)) (q (ReplayFast.packedGroup 6 0x114c30a88308c7318cc3228a090f4e3184418461587fa185206ecc4f020a00b442786330c8e16c431c80dd102118e601687748b570a8c2a58a6c85e316ac178815286e7175c1ce414d94160c8a078c26d06e602c40a6832701e209ec04d81d3035a0e2231bc7d50c061ffa319c4530d6d18661458c86805b0844016453d8e66105c29e461588de19442ff8ba8857704442a582ba8c13020c2f9402d8a2211ac3e38509005917ce60381908bcf14e45b245df8222152c1de4143854a1b120a0c28d087e115c14f814308de23240a08c408bb714240a745af98ba28120a7c28b146a09ac0f341498a7225da0a1c28d029e050c5c385af02921a620a7ca03051a050c0a78b868b4f28b43a345a18c42176a2cec1e1054a0d0428f8b488ab70fec23641e7935a024c0f345278a121c0a286c5090f0513ae28487c080af015c1ea44d788aa2ee2182c3f10e1505060a08304863b0a8c18e4143887e050a267c3df0d6911c6144859c878f0aac51242cd853e1b22160c45f05810b2e21f828d1191099621f843d0eb1069e16682cb078d04160d3810508ae09942d084710c8a28243878baf08d628e43f04265834e179c0d38105053e115c23886451412066408586510bfe30dc056826509ae154c15484eb099d135e22b84710c8a28245d78c3706df02b44124265834e041461b8221815a1cc2082c1a7020a088410886f4844304143c381a708ca04141da850d17de149c28a8221042210f4238864b0cbe191432c85d7053a1bdc1a0847506de0814278826509ae07aa286c50d0a4f115410886f68a1b10f410884710ca217fc2f986f0834f04145e481a70e0a1e1422b84710c8a282453a85270fb5000e2d38002834f149c5e48105050611c43228a09034e143453a879e8a1b1e5c2c5881c8507115422b879a834f1c7438f86f3087a1622082c10505061432082c50d020a1c3c3fd843d08aa11c432286510cb217fc0d387b90fc20a2c5f841058a1a156c30485df020a022455346098e6210f422a84710ca217fc3018702820b0a7421e8455020a11c22adc55b0ff61cc4304877a8c230ff412a8c788c130a3401ec03d17fd156e21e845508e2191432c81a70ca217fc2ad875f08fa1f822adc211087a115423886450cb2069c32885ff0ab5180e14e8bc6820b0414328455b8be6156c37345f384960982286c83710622f2428641a788ce2fbc0d385150be5143622a846b0b0629f423885150c8a196451b850c86470a2c33442b988ce0e1c0978b03016602e4193412f889e119c15c809b0d110226233812f0112026c04b83a502660682044c467025e17bc1918133074a02222f9c0a50a1917be14a80ff0311179e21e82828bbf084439845d385360a743f0428384221caa044ca110506022434445cf9886167455445cd8aae27d216ac2d5066d171e44b8b5e8413081c10443d78f2a14e43d7436986d231f202bc05707ad017617a805c8b8b2bec1ea45bb91fe22a4458814f116916ce2498ae48b4b10f439545a1887a1fda2cec2910ed9165e18a830f118d163e2b482290add16263488a0486c310a41b040fd81fa100a2c2c29b053a1f7a2bdc2c50f51159e1f888c8858b30441f882c48acb10fc3b64563887e10ec3b5421f87b20f540948ad8824b299c0928467043e2aba2aecb7d04be080c4a2455b851a08122a6c33b066a12fc1734541853e305a29ec58312d9143622a8b20894b115c25244fb89fe02141a342038a1a080c27d433983be00dc19c450d8406143229dc46b0b0629dc616452788d628e2286c25504a21c4227dc71904a6200a277caa3101513a6274836a89d7095c57a44e9965e174a1b1c363173e0d9a273cb67110a26f44da43ef87de11ca268c99b11860c1c4d0408988560222267cc171025130e09484c2898b0ff41f8872c8987047c00b4107801e001408344bd84aa2f145fe44b38a7215ba257c3f10fa112b613082550e0112a621d843d1095129e2d88c568947147c1ce449b8ca217fc61344978a3e2c82248c2910305123e24b8acc884b104c111441d881e206a20ac24b0cd10f6e16a8364879b14bc21b43c786be0e621e0cc1110b10ede2848a96809f035c00b4025809e00921d8c04f1839038e02780e28007013c0014399809e18e21c5c04f09210d7e027858e869b013c2c4433389e215b2194c7eb0b1620d215fc4bb06ad0af658582f90c990aee150855a8563115442a426f88aa1cba134c24917810136153804d00fa1952133c45d0a3e02b42c58a511641084612a8332840b0a7453841f1853e1eb42c5419f90da2ee209ac4e11569013e15e82bb009e0d3410283e7026a1b441088a67033d04d610283dd033e099c09a834d07fa0aac027843f05760af413484550c3211c4052865114d217fc0f8867c84d30d3410283fd033e0aac5b9867e84cf0d34102819f05560ac2115c4e7065108460528618833f067c34e4205869a099c027834d087e05c415f82bd04222ba20cfc04f069a10fc1028211033d08161ee834d08ae013c21f820504de09a41fe83fb0d0a1b1c1af819902161b5403a838b0c8e16c4115818087170d344fb804e86bf0d3422b804f087e165a102c04f02e20d3421f8457040a317a158cb7305610ca652182ff00ab015433c431d851a045c22d86c8838b0aa42a68580809f071402786e080db01b400b420b86f6) (q (ReplayFast.packedGroup 6 0x541f387fe802b004404a80fd0f0e115c3f6829f002a2e9c0868217024505ae08b85aa81fb0254008878708ae1fb40ba83dd07f60fc43f887fd01fa1fdc5dc864514122804085807502d505d63f6845702ea1fdc5dc86510bfe048a0bac29f08ae2bac00ac0150ebd025604a87d882471fb451687b8821b10ec3fe40958022084c04a81030fda1e1c38781410ebd02562358583012a1fb43c3870f0ffa0a7c22b843b0c4e043436286510bfe048c53b8636826b0a2c21d8542824728b43da409587fa0c1201cc49f1819004600880951015004601c801081a708ac54c81908073097409182ab14ce014c56280b102a211a45fb80eb00de05bc05b80388107299c23482ab177a020c15b8190802302543918265002203745628a6708d6160c53e813506ce04b40598174802309940088a6701620aac2348bf701a5099611c8105011211ac0088583026b11a4155817914fa2b2c1a181348023158c3b68be9106e20e40088a0483eb11542ad4095812a1f642358665012a00b40fa8469012a05e4235826f075e0d3c2288ac50b0609940668a7d159613841d98bf30a4109be10886e484cb11ac2c1855c83eb025409c828d053a184438a413988aa09ba016c811005a1c5a04ac13903ea0fa41f98095024609943a9829b049611ec562875d0216114c1f3854b094211b21f9c1f504250fa60fa843f051a084c091847b07d2191c32885b10bfe060c23e87dd01261ed21f4cc6d0fea135c3fc42178bfa188463687fe8427037438741f58366018c3af83e9051a11ac2c181f50e66085c32385b107e6280a0faca7d1596138421f81f507662b2410b86470b62060c04581cb04250fce38780df0ff90fa611c82ab08ce05e4235858314fa0d0c38787fd0fc20a6c34743db876613ec5fa4217887e11bc5d584550ff107d638783e90ffd04e609c81b388d619920bfc4210bb904e60d9810502fe04e20d9c17f0366018c14e85e4836711ac2c18a7d00c605fc23482ab02f20d0c1f9417f836610fc0bf85c6836711ac2c181b314ee0f6a0d9c46b0b062b2c53e84e1156a11ac2c18a7d08d20aac0bc8343053a09bc22a87310d1e214a09cca67016211a41558bf701ba1bac069c5ef039211a41558bf7158a04e40d98a67052a157c0fa80d3042d048e5bc8259024609b433c45c781ba04143758737051a19ca1a1ca5f0686171a2f2c6eb0efe114c1f485e5069e310c375877f05660d545d143f39896310c14e86eb0efa0fcc53d84550ef50f6e1378453056102ce1bd80b3074a02641ed426f851a10fc102425788a609ba11cc257047119ce2298204812b28a45a5809b012e0252338c455040905d62358175083625b22f2cc43189629ea2cbc28b0e0506c628a839c81a705e406981b1050909de0f782a104ee17920cec2a50339109e36b86710ad50e265ae80f70ce50cb6226832c809f01bc0ae804e86cf2b242498a3c861320f440c82510fae0c241448801053a19a42fa85d706ce215a184c7b3053e0a2415785f50bae20043eb885705f702b4251412f85f604ba109c36514ca0b6410942e381ae235a140c009000a04ea0e5c0bf14cd068614b828481af165c0a7407191b2311c18488ce80d700d4171401780e201ac00b40b7816e299a04ac1510852109c0d181a1050202cc1d281cb01ad0096012809483ef162c05685bd141217642fa851f191103b60fb80ed071119f604c82da89670fe4259462b80e628822f0cb7b00b20cd2199c3eb16290a4603980c684d30a6c13441b981ca17841484039941a06e45cc8a8d007107ae1f58332837b0aa42eb862b03d606f45798b3914c5113e1f589f8838b0ecc0e243678a3e113a16dc36506ce0b6c1a280168cf709740b244c984aa1322191c28b064519e6058807301d605920a6c14d0b1519ce09381648ccf16dc0c242918522306a2bec57d0ccd19ae12e89fe8ccb160c2c8465d959216022c8c4690556164231fc0ad092d18e61288b58832b02940ca81668a370944334434d869a2e5a075c0eb01f2005a28bc51b0a2e0ec230ac40515b90c361c283e30619182600180e68c0f0f845f045f388b22c845ba8b3a8b3b12e457743c78cd217d42eb85e3078d161e2fb857d8c4a0392293c4f10a49113e53380a507390c8e1918b44882f028c06343238c0e0c8a1e1c57f0afa0ecc27088970aaa0f0c5c0431d88b20d04483418f88ba1672077c295161a03bc0e9818e84fb090c18e414f938227a418888d8829323444db86da82231c8c39c81110e5614443818527029e1bac13e86fb0bde03c438b851302921cd213eca2d0bf6197c5f2872906fe257a088c72b02221bec15586550a22149c05f895e82231c8c38d829b0e561c0c293814f178e1bac2fa85fb0896282432f8b4f0e6e2f9413e872881bb037432e802d020a1854427882302220aac2348ac514ce2fdc5df81390b0e06c630481b0822304441f48639083e16ac61f40dd8cba041431f80dd158a2efc5338469055619740828417089e2aec27d85f3068d197630a865d0cca17be562826d14ce04b40e985ef0749199632e861501e2105e082846b082e00b41fe851312d2213429c88108cbb00b43d3802d0c7e041430a884f0abe2f5c362829f106108fe1548581162e08fa31fc02d020a213c31f8105005a18e4427463f987e2f2412788108c2b313c082802d109e) (ReplayFast.packedGroup 6 0x1fb2010c3490192000c055804308ae10fc23786470b62005435187bb0f6e124463282a500422e2c62080a70049010e0648457015610fc23786470b62025400180150842319c06c808b041610fc1378457087e11bc32385b10842036432485930c8a2824226813d011a0ca42028387046e0eb42998043054a084c620882b103a13c42c740438d5a1f8c3ed87e709e2010a046c43f08ae11bc32385b118ce023421086490b26192c32f8091054a084c28e8b8b0d7a20ac05484f101c614a429585190a0e0ec41c585470ad1024622b843f08de191c2d8842101b6319c04680210c96183c35687e301221f9a055c0c9000604e43a4405d8006025402e83e7107501761ee805d0685024617480aa808710fc22b846f0c8e16c421080db18ce023404886490b26192c32f82a30b72091c25280430b1e15b4071835f0a6e14d42a485170732141429240ab89e20c641a680ab022a065a0bec0030ed904e63aa81e1054a115c3b4851f027202b40bf40c9800602060d9879e80bb01d41bd808080070254001807b13a201743a280470e95017622b8a2d0bfa18845dc805d0eb216fc3b9405d945a17d45048a0102160f741f38217070e11941fd82cb00ea0324009817d065a08dc02b805c85971d5c2df876e842f0edc3ae40e7802a1ef2064c07505a60dec201833505ea052a03dc095000601ec064843f03660dcc3d540c983660054064829b0f1208dc1f3879281930a3421f82b30bfa1884502878e80f706cc3a14003812a085c03d838f000610fc00a817504261d82001c457027a2dac1ca846f0c8e19442d885ff145a107c001407b88e60a2414f8a6e8007010c00a85a70d42280c4e480210192039c03d8002841710441054217842e0a0e0d98782842f11cc32885ff04c209442574095812a158c0d9821705961e7210bc3f10ac60054141821705971fa42c48832842f115c23786470b62005410b8c1104df05d42c48808842f085c3aa4139854a23ec2d082fa826b090c25640958272274409c8135098a04e4167826f0eee2814023809484df0fc409ac1b3059604d209cc139036611b413783e909360b1423e446d802a0fc43c84139836604e40d9826f07d2126c2a143e983660dcc39f4139802a04d40ba81390f1d0a0e2b1878b07d216c4323828308d90b2e14f84570ab60944165455b853e107c21d874d18ee2f1a2a1c46f08aa15ea257c6510bfe180c0ba441f8512150a09ac0150ec61d1c09a873a87d31cf4608879c865b113421b8345065907ae2a581ea86e7126c50241178a72045a132c5d7094506e6128856682470a841ce4117848e15aa089c19107661a0a07ec1ef048e06e207ac509018627c200ac1170226048c0fe801101fa0b0c07a801518da19442ff84ae824707f4008878301fb07f407a83e701f9044e5d3814281fb050c08b8ba701fa10fc0fe80150aca107c30185f51412162c3bd40fd822e050c5d381fd01ea114c23786510bfe191c2d88015054a31040898b8b0152029c0568117071e048c0fe8143027a1d2c5f4818103061a9407e41238c06099208bc1fd01ea114c1da8011002a045c36681f307d211ba08bc1fd01ea050c2ad83e703fa0054152837301ea114c0a1846f1882194408b85ff0aba048c40f86030f8115763a886030ed9156e5ee8c4a86e707f407a83b5002200541b986cd07d22eaa257c6030f3d10d621a85b486e707f407a83e706e607f400a82a5087e03d45c58bab015a19442ff8603106d0dce0fe80f5076a12bc00a82a5087e0dcc5c5416b82d620ea279c83b022e207a0b5c3e702d6207a12cc29b0f31048e12c8122895f0f9c25744d788ae11bc167c2cf0ca113161f8874c883f10fc3a8416b8546045c0b5841f188112b608b82cc894310ec39a447d940a1ea2233c0dd020a1cda0a1c1fd028511461bd8a78835700fc32981aa829323440a489b711c2234a210c293087e06020a2c4f309ea05120e4c05901a506260e4818887e7148c48f41e78526079a1efc43f0dd5050e07a817500220f7c0a18723053a310c15985f514121bec2c5873082870f7c0a1843f058615943a882a50f5a31820a1c14307e50f7e2288421054a1c8c1ef855f0e690f7e229843b07be165c53d44518842157c1528ba5141219142fa8143099e2da430187d288431bec1f9855f03e50fce31983e98ca217fc619879e876f1d3c2df877880df16fc398406d80de01b202bca4100ad0dce05687ce86870fec41642658aca0a941324305968e20e2161c43f0e8509be21f843b0e8107ce21d87ae81eb05d40f9801101ea09bc4e880470ef509be0ba876d087e162441b422b842620da10bc5890ed1084e5b6858a83e700440ba80f50f3e1d0c09c87aa820710ec42940f5842603d441d810316962bac04587d5076e213a081c55f0e660a9422b88590876189c53d8651051617fc25640f588ae085c08181f301ea2e9c5a58aeb06362f5c04d809703a60f74261806908de059432882410585040e10b810502060a9422b8047098a08ac2fe86210c4e214a10bc217054a04140818b690e4209965c580ad106d08ae5e3826104aa1bfa109c7b10426085e0f980f51696026c04b81d3098601a433d42138abe1be43cf8c77053a2f1c13082550dd907962fa80a506e505d600a87d8824703d40f28b4a81fb00843044095887e10ec3ad401581fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c74562808302360a5c53382ab02f20a14298811280230394230813504a2008404a8105084a04743d083d70f5e15f4008411d84a20a2c14f845b04fa0c3416688271082042c278844f0a8a04ba082c30d0bb6213204ac461081e10741be81050f4e02543d5410584a20a2c22d827d0bb60b34411810b0c5500860728135023a144c3a1829f0c7200843be85f90b26041208ec461071e10741be811d053e1d0a08ec6390eea04742fd85090cbe2f9209ac765026e04d41be8795053e116c5e388150bea17dc2218a090b62319c5c2808b014a0a4209bc461083a0df409ac5db102102561458445012614241a083530c2e17fc2ea8094825f096c614893a81cb1f5400183090f7a04bc58e8463026a2b1408580e501fb103c0e5881a81cb039406e87fd01fa1f82072c5f50bee178c312862901ca209a09ac5d304a20a243b3875f158a152c0f7841502162e0c116412f8f7a1d443c1812f04a22e242fa8a09081e116c1288289059a042c14f862b026d04be09787870f5e161c06e412f861a1ff40fb8852820b14e41f18251002230642b787710a8a13b4209825b020902b622d858b06820ba40568a52823b000c3be87710f02103c223811786fe2a7a03dc40900f504162e68557135e15844fd40cf8aee154c06740d785c6035c62d814e81b7119409a40c98512023629c808c808f1f1c2848830805b000c41e401187d62faa001c02d0022000c0238211027d011e01681750022000c0a1802d008d004601681750022000c0a1878b0e260ff41098808814f152c59d8c73022d02062a2823e80df0a7c12c403d853e029a016c03d005a094c09e81fd0a7500f6016806f019204f401e846b069e14f201ec081005a00f43ff824f0f0d00f6144803c810300b403783fd0102036c3cf810510720384129883708aa0c141788648820b04bc06440db84561fb2040c02d00de20ec06d883901020d3c0644081804a1f1a037c02d00de0204082811d08e22df40a0803d0ebd050621f86df176a11542c2411d805a01bc040810508e211ac08e8457028209a451c8766823b1d0c1b687aa820b1dfc1588bb4810301bc08e802c80df00b4517876c805b01bc001872304a20204016834f0e6212842d7408180061c3c00180810e4501be00186eb005a01bc082800307be1c8c381817f0e1e1cdc14e86030bfa1cc4511862103ea0364201872880df05f40c6800300dd0636001870e82ff1bac162873482fb000c37d406f80de1c0a0b5c1e10bd505a627d843682b7055c26040cb8c7e29440ce408f870a0d040b88b7716420bb4175861b0b621894065858d030a0e5c2b88573011e069a09bcb4f03360dbc3f0411d8c3e2e8c32885ff026e0a743af410580220ed40168003020a0d3c3918a670e06128439987310e1e029447d829d04ca1912082c00307be1bac229802d058a31b439a86450c8e19642d887310922022c533870f014a147c1ba8377067e114439440db88a6223421d853915ae2d92040c28900061bec110811c805b03240ad80030102050c01640818512000c06480db020a0a7c0408466820b032400187230006032409f81050512036c12b82050e1d056e0018722827f050c00886ee827305445c741358aea0f6208ec457053e0472095c575043d04761288c34808f011c4094115803a06aa086c3ed0bbd040e22682da81eb113433e40ed88821a7a073c4590665038e12984b28157003405540d787ba035a06ec2890a35036e2d28110819304f406e401f860e007a055c013040102461748316808715644bc403185020592010c77f0efa02ac3b34015819a04ea001c0030086005407b85a90136008401884e8804306cc0108003002a03dc2d4879f02d60174048401580420054235851309de160c4c140ab8a72091c21340a9868220da010c0a90042010c3e5843d08ae23142a080e681530084141403181ee0dac01885a905ae025c261407b82562882010c0210152000c03d81b3002a1e541458251015600c43d78513187214e44a0896904b6102c3cc87a1181e0d541f740ab823e04a40e98b5d0f5e144c61c85391282056c4b4403181ee10141c3818d0b5205a40b3827b012e01a4027402180f6010c0018031002a06cc02187a705162f5c408884d053e0082018c0f7080a0dac2d48031012e13a42618214811b04fc04640a9887a1862040c4530101029e14e878680f7029c001807b01ee16a4021846b0a22160c07a40a78086213c03d828b0086000c0d9801508a61e9c40881351046017407b85a90123074c034825b071101ee048828b00f610f4643407b81220a7c22b828b0086005405384a9101e01ec34a40a7808600541f3829f09ae10ec4068c170bfa188458d4091802a06cc021809108d6144c3ca87af0a7214442c1850913f90256503863881231e343d287a304a23174267408d853631d2040c3e70d2901ee1f8884a8087010c3e3804303660096012879e8087000c0218b9d050e2ec414f845714e2040c023810c808706cc0018bb103e62e7414387ab0ce21e1a001c0030f8e000c01280810007010c001807b014a10fc61b405d823a03b2021c04308ae000c052829f033628242fa8015182e169a021c1b3002a1cec16183e88043115c0dc400380420324001817d00861f0c3db82670f89010e22b819f0fca16fc417402180ba0082012c8370b7e) (ReplayFast.packedGroup 6 0x1874306862f01220b2441c844714ce2b1408580e700fb0eec2a2838302d20642032c003107a01843cf837d0fda118c002882d09e20aac1a8883705d2147c4ea89d7150a2e64287406180060014416883705d220f427883b518e20df441880ad0fd9011e4888c8b12a10026002882d001220ec1f58003106e001441680470f3e002441d82e9107a0184391810f00ca0df44a9804b05ee16cc27184df12420fcc491406593a6012c48d40618006011c3cf8009107620dc22c8005105a0ba441e8461166e20c4032807d063a18743178061077d01f603e883680cb20dc032807d8a3e1fb2032c003107a118459b8831106e001441680470f3e002441d831d0c46170403283b9033a1fb2032c003001220ec41b883d08c22cdc4188005105a0c7430e862f008e1e7c22c82e907760186085862b09e5011e001883d08c62cdc41880611072002441d8005106e0d043f6882d0a3e0c7430d8613008e03b2030c003107a118c59b88310fda002441d8005105a20dc174881b0a3e0c7430e86590c1a196c533835101720fac0488527069623ca004c00300120e0c41e845f166e20c441b8065000a018439181250f3e1fb40c787c68013000c41e845f166e20c441b8341000a20b40328839059200243b6844502e2018427883f50e4602bc23d879f08ba0b1c04987c680cb000c41e845f166e20c40028387106e01942a783d902aa1fb408583510f3e1174065406580060014416883d08be206c2788b371062111c41b8341070e00243b684450f8e2fa4023851101260d4c30b85b7030a036450783ab1432131c31d88f48013000c41e845f0896121441b87c7166e20c4002800905721e7c0c787ec8013000c418882d107a20e415e82c907ea0192002c003107a001422f837f0a7e0022026c40708be088a004c003009a20e441e8005080e1c8c1bf83f912b50016001804d0e4620f41bf883b0012103403e879f021e001403f8c0b153a2442002c003009a1c8c004883d081a20e41bf8085000a1db2042c0df120101fe001883d06fe001203ec003107620f4004840d10720e141ee804d0e460dfc35f846300561db43f681710886037c03e8a6705562b14052810b106e116403f8831002e207c55d82a1021a0cfc31686350b1a17a413a8a8a802f02c40e48179038a04b40d6838d002e02cc16a843709fa051203fc51f08b2110c1c28341092e16541398b9b011d01f6001883d107600242068839089211fc4188a67158a2b2c53e80a5021620dc2a285150be50026001883b009a1c8c41e837f00fa1e7c0158a8f0042299c3b68439088e1fb441880a5106e05c441c851f08b20d041f6838500122c8203ec00310760134391810f032620f4230837f01ca14fc22588390eda0f9406f89031226302c54e404d800620f41bf841301ca01343cf847b10762c7440f81e9088e20e403a883716f611645338ac50162042c0a880a7006a19ac405404d800620f420980e5088e20e4225876d089210e41bf883710621f1c5f480470a22024c44e8b4313d61b8c30b83910ccd00262ca88990bd90016001883d08962a7c001883d082610343918005000620e441e8083101613bc28980e112190016001883d0896009c20684130012041c0318005008e144444e4005800620f42258063106202a4206883908820a542098005001e18f4013883b070a00ac3cf8723021e116c0b981770b1a18b40018385107a2cec0868545103e11841548ae100fe1602004c00300561e7c41d8723021e20f422580ef153a01f2002c00300561e7c41e844b000e0024002804d1076074c0e7864d064e03cc39181bf021e01f6277851312390136001883d0896117c2428003107a013407f8082809b000c41e840109de144c4b0402f971e031a015c003107a0134015809b0c9900ae001883d089601340038005039e2acc23180d9006a00ac0798101005e0e8c45582790346042c03e88390e46202c20c80d3066e094c1ee84ed01c619bc2d6815280fb2df412f820309de269a026c003107a013403e883b055619540ee8085058101f6001804d107a2acc23183b5055619540d18157028d01360018837107a2acc231844b0c9a020c15a804d101609e40d2881f03462fdc03e810b02a204cc391883b048a1164069825f014e20e42068c21105903960018117107902be448817b1149018641684f110720fdc1a482c900c2252a032c0470a22272a030c003105a20e41fb883d05f20af40bd876d01be243a020c459070a0f8417483ba804722c4492892d03be0104499806103be22c4492892d008224cc25f8301126e2bfc05f802311d223dc1ae80af00ca24fa030c06111ee02fc49b406189ca24fc49b8ae30656008a020c307008203943214041860e12e426c8041003a219c43281050b962a240e08a7305de2424150845900c2224c2cd81e1147e296416881b7070a2e8414781ef0be10416183859905f90396302859f05f9008e492893d096a06a457f88e9188a008c2e180e5128212fc27b8aab09ba24fc00d84f90a5a12aa072c8b101ca0c2c49c8a19073e30ea072c8b1096a224a041c44b1619008622482268023000c008885d0022039401084610efe205c12887b1053e18e45db85f7109e16c41be841d0781004607280110cca020c00182510f6620040a68856812b000c3c0408380062062008c0110043)) (q (ReplayFast.packedGroup 6 0x19340b180c1012e029c027410d9356266407a899e80030c04000402b862200aa082c3130055040e187802a82030fac01540ff861600aa07ec307005503d6181802a81e30c54015408f852a0622022c045011d005e00b800281df285c1c385c481d70dfc053807501a22ab407982e70bc102d60b785bb0159004e278802a801f004c00780b481af035c19e802a81c30ba40154071867601c401540df866e139c01540bd829200aa05cc3ff005720b43f8802b0f4207dc41f409d808e2a2a04dcbb704d6079a019ca670162118c23d844b03160484019409594aa00340078a1280d32b140288a6680c307c4030404f80d2013a048c37d06ca0e84430402d805a0c92047c4d5158d010625c81b6805b027401a8a0e8047008c49a4003805a019414580030122160c33280df078e02a2001c06517b2000c2f7802d012a176c04d807f158a04b45d6826d047202ec05b81cb0b0612f4565808f0aa2040c521804115c606d419b407180e2311c18a830b13a9029e214842e81330a7c4e48181011603640ca80c680ef0f2c3058076811b004427740858892174459a8431166501f6215867680db2d5c03180ac80a70a54455808314ce07fc562404180a600ac030803b00fe0aac2348b7d14ce2b141a880a9010a106c33a80a50216147c27882e9008227844ee89d3011e2e645718a1915560e0405c836880a7299c048802d053600ec03f8061014a02a4029829b04922d6403240538bea175c2518064808f09c4131832103d900ee33280050076299c0588ac5023601b423d81e908c616440238033089611fc00880eb167d011e23180fc8077299c0588ac5023601b409c8b1d00a611ec15581e908c60df40108121013210745f38011008e00ec1b2404795722f6a01dc4cb05ba0d5c0ef4033958a046c53382ab02f200cc1ed8190806705e415b852f115900ae416803b0056005c14e8a67014a118c1558bf7158a01f4023844b01de28cc40286690bea175c046811b0066074c326408d8e4a128c37e407d807600ac58e8728807700ac09e803b16fa011c078841903962aca023c83f0056005c14e8a67014a147c3b8828d056617d42eb839d0f9100ee4108a330056005c14e8a67014a10542fa85d7107e128c3e4403383d2118c225811901e60e9434440178066005c2318a67158a0724085808d00761fa43f387eb088e02243f183ed09e20ba403e8047004101f622c80a502f21f941a083710c3a18bc03e83be808f02242318ac514ce0aac0bc837d008d02360198ac50392299c1558017014e118c0bc80ad0e1a1c2c384837d00420de438384f105d2011e4ea8b99151a286427b84bb06ca0d840ff8358807700ec04487f1006600ec12a8463088e2b140e48a67055605e4023857f15962eec2448487076613842aa8b81017a08c41cd84d0808f00cc3ff803300760ffc56281c90ff60ba4023848312a5011e0448463158a042c023881a8113118c434403b802e1ff2019c0170ffa072c53f4017802e1ffc053870f000a2b1408580330ebe2df40448aa70fb21f84070808c80670a3410d40178ff6116400280a708c60aac5338ac517ee02c4085803b006614540c88545002e02b4515862d0b6218945fe875f0fee112c0e784410bce1f6200bcac50216118c1558bf714ce11641c283b5071e112401080f5002e0f7464683bd075e18b42d8875f17fa1c3a019c00500762b140858a67014a118c1558bf7076a0e3c05380410fe200cc2248021002e32341d7875f0e1e174c3474033814a1164056803316421fda019c10b08b20e3c30d861d0b6218bc5fe8a2b0a8a06441d984fb0ebe118c0bc844b00662aca020c04116ea0dda07ac419004100ee562810b14ce0294053837f06fa02b41f2803b06822ddc17487f08077029c1be80ad07ca0dfc562810b14ce02941da838f08c605e43f780f500822ddc3168631067e16c42ca8bfd06ee1d6428a844b00760f340c840ed854e195423181a316fa0df401080170831029e0f4846308f6299c56280b1023604e403680a701da0dfc29f8a3108262dec3f4844b006a19ac00840ed81da1fc2053c0ff01da2b1408d8a67016201b409c810b08f607a458e87f10fc21fec1bf841316f6116405380350cd61f6207fc47b0ffd03b623d80ed0ffe0ba43fd40f58fe60ba43fa40ed81da2b1423d81c90fee0df44a840ed958a046c53380b100da029423d81e9163a03b43f087ff0ff61ff422c82e90682052c207837102de1874120859303d503b623d8a67014a2b1408587ff0c0e1fea073c29f035d03962498c0481c714343d340df80fe032e12a8004809f056402740b386fa03d2057c4610ba1000e0018308815b000c08840a98006200204dc00310a102460018828811f000c42d40858006217203fc0030e71019600187d680c3000c42b405d80061eca015c003108900965ae80f700ba103c04b812700da059a004cc3b143100163f687c7106e147c00285d900c220ec0128b7d14ce207c0528122800b20dc33685bd000a162c3cf400580060014416883d0012018441d84f108121c8c200883908be05e45be8a67158a0aac40f80b1079e0f141268acb0322120c23f8b8101c600ac1e4852110161db41a384db01be268c485820d041e10d2030c00300120f74002882d107a01843cf817908c61fb40328831106e0ba422c851f063a) (ReplayFast.packedGroup 6 0x214c2a28614805b26c43e5884903e21fda014c10b02520664527845d092600e40168852804f21ec0208015004e00a40948a4f092600e401682de8053117c0b383d900d60be445d827f019e021c0694027870e0f4417c8166803f001c056801b84ba012200ac01311ca27cc07f89e2801b295432b805c800f000c056800b00e6001c00d837f082627fc0b68015019a0a0419a8071027612fc1d3800d00a203ac20b401b800e02b4039801b003e0052011cbc30152287200ac00b02da02d402c8014803f007c03b8002803f000c039840f0906011a00dc01f001602b4001800700e600bc2078031004e037c0ea81d10152008423c80090052001407180b30022310c00d829f043a0acc01180d90bee014c2d882291362208a014c07301be00240ea85110052160410c808d13dd00a603980df179e2a12013c00b015a000c0038073005e103c0188483004322e44a780fd12b1007e001802f02ee112c00f80c308ee120c45582790785007e001806d001602b40038073005e103c01880df03aa0744054850b001200d40ab89270052008401983d7004e05cc1038919110e22fc4ce8995003e262a01ac0df0012142c493811100f2007400283a90412090c4d3402f800e02b40398003001605b405a80cd0276003401a802f1542318a01ac003015a01cc05a80d902da042c003800b006a014c00280e300da03dc15e8aa70752144c04a40358a22030c05a804d143e2d74024401d89d6208a003c0ad00e6017c001840902da02d428880071176122c1bf82f9009a2bec00e88e6800f02b4039805f0a2221ec001840902da02d404e812908be001c2238a1f10d2052c07d8387086e0a5c02b8087019e05540778a4f03be124c0dd4007815a1444039805f000610240b68129016a00d400382f9009a2bec020c01d11c6233408188e4803b00744e580f113990076082802b13e5001e28880ad00e6017c4bc8003081205b405a809d023e117c005837f014e01f402b83d50146035c0ea80ab0002166c2cc8a590b9600740fe8109030e001c017401d8162019c4c3898f003a0102058c9970b3a2622055c51111c6158446040a3806e0c7c0ef4035816a2a6c1e9804d06fe0ce419a84f5006a1232026c2f90099027609480030812117c039844b01a203dc079811911562c8c1bf80bf0a220b842618279015610cc095858107a6013202fc003081202d406c816d0252042c22f800b00be112c18d80d101ee03cc08c88ab1646144c1d4837f017e001407182e1098609e414380ab086604ac2c083d3012b0224047c29f04a20abc08685f50a7228240ce87fc8113214c064882480d3108c3fd88250f9e094413b405f8006102405a80d902da042c029c00b000a038c0598c43053e0acc2fa85f7141216c46128198809b013446a88e301ea2332026c04d139603fc4dd404d805603f44ef404980220012023c47908fe00ee2d18a550cae0bdc00680c7093e12740518177012900c617082f9006100ce25a84b9138500a64938c6b0052231a013c049036e170c2e485cb047a017c45788bd119e089445f40219142247446e89d9113e264c00f89c4802f123c07285550cb9002e0018017000a0a740e580bb14ce2b1405b80a5001600ec00980270066310c3a880210a2a147c0c886e90a8a095405c887080430a741ce85d90bf619a412a802080670d4453380b1055601a42318ab3011e0c9c32684990832037c1e782c11732160427f8520804f002c00980050076005c14e828d004e00843e782550a3e2ca415740278016004c00280030076299c05282ab002e118c010828d053a095405c82af10e217d42a285d703621602005c003000a009c019800b0892013404480ed14ce029400b802118860a7412a82af0bea175c023875109461dea023c29d04aa0abc2fa85e30d1e011c3e687bf0faa147c04e40478bea175c25188528017000c00280270066310c0448a67014a005c14e80ad001609543e582af0bea175c25188470d1e1dca005c003000a009c019800b015900ce53380b108f60e4c209801101f22d02005c005004e310c001808914ce029400b800b0a2a2ffc14e85f50bae0e743a8868f0fa5002e09e81cb0006299c0588ac50556118c0c88a7d05fe002c0ec8231022e101c23f8abb180e0d1a005c00308c601a40c881c70396022405b80bb000a00cc0058037016a0cbc0ef40338a220372013c1cb0006022453380b1014a02dc56280bb00d2001400b846302f2112c55988ab011e00cc3268027050e12640298c8d01be071407681d9028a035405685111702011c06ec25517be23ba023c8490a3e0a7412a87cb16b2222c44480471129034e24a82d9068d002e01a800a81671d44284877480ff004c4b94055802604042b6405383920154069402180421c5c00287310e1e299c14e80dd0a3e02942fa85d7073a1c0a010c0ad00fe112423482ab02421cdc010897f00a61cc43878131039204b4076851f0166103415f836701c2004c4f2402180fe008405641218472014e38d807f00a61bac3818293000a1cc438785d314ce105428f81e4823b004c294411b8a5e2e0208bc1d700e1044e01580f111e104464e389db01fa237a054cbc3147501961bf8413045d0186009847480bb318c063400380060174054806500c20012087c28b13cd03062048010809f057422582b504f6))) (q (q (ReplayFast.packedGroup 5 0x66002870f0e0600640f887308033002c37d4015800602bc0004011934a000a006c003134a0002003c9d911ba03f44e240018002000c056807304b6001c03680110826103c52d800d002a037c0e8841308c22bcc154815b06ad00560018483001a096c207841314b601cc010400d8006104c039807b04b6016c00681e3079608ea008c001000e000c03680ad00e601ec12d8a15168218ac50f80d901f2042c008837f0a22014c2a68b7b015a096c1d380a30466010a008c00300e601ec3158b410096096c50f801105f202f4285804c80232d04315810b01b2014a003c003015a0004039807b000e00443468048802300040018461000e134c55280ad122e01cc03d825b000a00440bb844b0032059444b80e90235001e00180ad000201cc03d800500061184056801100ca000c00080ad0022009422581770552118412d8073000e07441ab81f9092a005400c8165046a03a413d838d115610dc04b83468033055c093864c802b001c00180ad0002004401282bd0a262a9c288825b00e6002c50a862b016a1904085804d01c60ea404787cf0a122122003c003015a00040088025057a01cc0038a1514aa02f2003c003015a00040088025057a112c2308073090600ec06f4001802a02b400380010006102400d4015802a000405680030826001c0ec8511002625ba00ac001015a000c204800702c201b4002844b056a0a1c120800b003a038c1d4829b055e17d42f186d70faa14244274001800e090400180ad000201b4027801506fe030c05f864d11562d7406c82f90a220a1c0ec81cd0082007400283a905360abc04485fb0cbe047428a85230a3e259c00c87f711960d2c453401f8c162c642c0401580022a840014001800e000c056801f002a0dfc2888029000207644b740018016001c1208003003e00541bf80ad00520014621802b004e144422f886900ea13b460480d700e200dc17a8a4d000100ae2fa806f055d00064f6889b11b6227463589271322133400084b1007e166c2cc8a590b9618040db866102d6070a013c00306fe2d4c4b2842d014e117c2bc80db0aea047c1ea82f30766148412e81fb0a02068200cc1130056273c4c688fd008a2a5400c40158006007c22f8007048202b4005802714fe00a4288807303b2097400a80d70b9e144c17c8b0b02ce031c0858ad1014a2c042c0829913de0f5c2778bd3055d00a60018b5308720904005800501c602cc62182610bea17dc50485b100e60262013c003003e117c0038241015a002c062851103b2097414b85cf004e001407180b3075205cc14f82ad0bea17dc50485b1182200b406c8167021600a40cc845d00d2) (ReplayFast.packedGroup 4 0x4f4004850301c60df404f83af166e0d940488a6108320cc400780c680130014003800308c22a9c000825507da0ed409e800b0f0e00f433481e1064617d42fd85f90116175c2f1865f0b2622ac32682bb04f61e64004886900c21eaa004c7af020e2c9454e8080800f002c001855f000e1ebc1c280090c9e030c04580630a221e9c22087ab08b20d0444d889d15f90026031800b01c6001e001808301b2000426480048003001c00580090e86006400a825d00060004224837d0016003420780090f5e104c5a983dd17d2001401e87830f621eac3c38459070a147c0f080610cb6198c0de85ff082a1e6200ac0030032001c00680c10009001e0048003001a0064209840f000211241be8b53001605dc0368b9d075e027c00d83d70a2609e40af8161018e11e400f8363000e0d141ad84cb111e077a004c003001a0064209840f000211241be8b530016005423c800902ee01b40508b9d075e027c13d827902be05840ab8363018e0d1444782350046005c2c08c85179e0b92004c00d0006006400280c103fa104c00e840f00020df400981f712ba076c0ec81d503a200244598937124e24bc4b0824b096e045200ec00518860064001800106fa01cc006840f08922d4c3bd885510a6039c2218c51014a17dc25380c680370df4050809f0109)) (q (ReplayFast.packedGroup 3 0x24c4264011801a2d44001400f9176000a006c003080e003400881d9002a004c00740158006120c4a240118006101c008801312b90046001848300fd003e49b81d912b900360658000801309540004007800a002400380010016095400680e3001e1e0c04d87a6801f002c3a1400d8012001c0058743000600240008255001612f413087af0bf617e432f85930022103400980550a8a152c3cc846105522e542c04009800e000400282551886279a003c007000200240028255021d001e0048007000200343dd825517da3182006c0010012094c3e3828913cd00260058783000e002c3ca8003000e002c0008461076a) (q (ReplayFast.packedGroup 2 0x2c003800100061ec442a814d0ffd000e00080070fa90006001800f001a10e4224844b088e1204288895f0002002c00a8004801b000c22f800d090a0014004800306fe000405c80131435003e006800308be003c4df8c81002210e4000800b0a2200144bd80159886038c0598c510bee16c45fe81830fa6) (ReplayFast.packedGroup 0 0x50012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17339 : (runProg 6 (evenMask 217) (s17339,get4 s17339 0) p17339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s17339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1315,Z2269,Z3620⟩,⟨⟨(R u65 Z227 65),(R (R Z6342 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1489 93),Z2475,Z4095⟩,⟨⟨Z503,(R (R (R Z7194 u16 16) u40 40) u80 80),Z503,Z503⟩,Z1818,(R u113 Z2720 113),(R Z4960 u86 86)⟩,⟨⟨(R Z694 u16 16),(R (R Z7486 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z2077 u103 103) u120 120),(R u127 (R Z3263 u125 125) 127),(R (R Z5185 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5670 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1360,(R u45 Z2299 45),Z3686⟩,⟨⟨Z291,(R Z6619 u40 40),Z291,Z291⟩,(R u29 Z1564 29),(R u113 Z2513 113),(R Z4317 u86 86)⟩,⟨⟨Z543,Z7378,Z543,Z543⟩,Z1848,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z5005 u96 96)⟩,⟨⟨(R Z772 u80 80),(R Z7704 u64 64),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2177,Z3372,(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5772 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1413,(R u45 Z2334 45),Z3741⟩,⟨⟨(R u72 Z392 72),Z6834,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2552 113),(R (R (R Z4546 u62 62) u96 96) u126 126)⟩,⟨⟨Z568,(R (R Z7441 u16 16) u80 80),Z568,Z568⟩,(R u45 Z1873 45),(R Z2996 u124 124),Z5066⟩,⟨⟨(R Z959 u20 20),(R Z7742 u40 40),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2217,Z3467,(R (R (R Z5452 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z6234 u16 16) u80 80),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1468 29),(R u127 (R u109 Z2411 109) 127),Z3830⟩,⟨⟨Z475,Z6863,Z475,Z475⟩,Z1760,(R u113 Z2612 113),(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z607,(R (R (R Z7465 u16 16) u40 40) u80 80),Z607,Z607⟩,Z1971,(R u60 Z3062 60),(R Z5119 u103 103)⟩,⟨⟨(R u29 Z1044 29),Z7778,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2244,Z3570,(R (R (R Z5530 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5600 u96 96) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1327,Z2275,Z3644⟩,⟨⟨Z244,Z6517,Z244,Z244⟩,(R u29 Z1501 29),(R Z2485 u80 80),(R Z4132 u86 86)⟩,⟨⟨Z510,(R Z7240 u40 40),Z510,Z510⟩,Z1826,(R u56 Z2750 56),(R (R Z4971 u87 87) u103 103)⟩,⟨⟨(R Z718 u80 80),Z7517,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u109 Z2116 109),Z3319,Z5235⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5700 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1370,(R u109 Z2314 109),Z3715⟩,⟨⟨Z317,(R (R Z6749 u16 16) u80 80),Z317,Z317⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2517 113),(R (R (R Z4363 u62 62) u86 86) u126 126)⟩,⟨⟨Z547,(R (R Z7407 u16 16) u80 80),Z547,Z547⟩,Z1855,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7713,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2183,Z3422,(R Z5285 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1419,(R u109 Z2357 109),Z3760⟩,⟨⟨(R u1 Z408 1),Z6841,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1723,(R u113 Z2557 113),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨Z575,(R (R (R Z7445 u16 16) u40 40) u80 80),Z575,Z575⟩,Z1924,(R u60 Z3008 60),(R (R Z5091 u86 86) u96 96)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z7748,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2222,Z3495,(R (R (R Z5471 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z6310 u16 16) u80 80),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u29 Z1472 29),(R u127 (R u109 Z2424 109) 127),Z3860⟩,⟨⟨Z486,(R (R Z6935 u16 16) u80 80),Z486,Z486⟩,Z1770,(R u113 Z2616 113),(R Z4913 u103 103)⟩,⟨⟨(R Z614 u80 80),(R (R Z7471 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1975,(R (R u60 Z3073 60) u64 64),(R (R Z5140 u96 96) u103 103)⟩,⟨⟨Z1167,(R Z7797 u40 40),Z1167,Z1167⟩,Z2249,Z3579,(R (R Z5535 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5623 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1347,Z2283,Z3660⟩,⟨⟨Z264,Z6543,Z264,Z264⟩,(R u29 Z1506 29),(R u49 Z2505 49),Z4168⟩,⟨⟨Z522,(R (R (R Z7299 u16 16) u40 40) u80 80),Z522,Z522⟩,Z1833,(R (R (R Z2784 u86 86) u120 120) u126 126),Z4979⟩,⟨⟨Z722,(R Z7607 u40 40),Z722,Z722⟩,Z2140,Z3327,Z5240⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5723 u62 62) u96 96) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1396,(R u109 Z2319 109),Z3721⟩,⟨⟨(R u72 Z328 72),(R (R Z6782 u16 16) u80 80),(R u72 Z328 72),(R u72 Z328 72)⟩,(R (R Z1629 u16 16) u64 64),(R u49 Z2526 49),(R (R (R Z4415 u62 62) u87 87) u126 126)⟩,⟨⟨Z555,(R (R Z7421 u16 16) u80 80),Z555,Z555⟩,Z1859,(R u113 Z2934 113),(R (R (R Z5034 u62 62) u103 103) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7724,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2187,Z3452,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5809 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u60 Z1426 60),(R u109 Z2364 109),Z3764⟩,⟨⟨(R u65 Z441 65),Z6849,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1736,(R u49 Z2579 49),(R Z4627 u103 103)⟩,⟨⟨Z585,(R (R (R Z7453 u16 16) u40 40) u80 80),Z585,Z585⟩,(R Z1947 u40 40),(R u127 Z3043 127),(R (R (R Z5100 u62 62) u86 86) u126 126)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z7758 u64 64),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2230,Z3505,(R Z5488 u86 86)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u29 Z1477 29),(R (R (R Z2459 u16 16) u40 40) u64 64),Z3864⟩,⟨⟨Z492,Z6995,Z492,Z492⟩,Z1789,(R u60 (R u56 Z2645 56) 60),Z4925⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7477 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1999 u40 40),(R u45 (R u29 Z3124 29) 45),(R (R Z5155 u62 62) u126 126)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7811 u40 40) u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2254 60),Z3596,(R (R (R Z5549 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5645 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1355,(R Z2292 u124 124),Z3680⟩,⟨⟨(R u72 Z277 72),(R Z6603 u40 40),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1553,(R u113 Z2509 113),Z4208⟩,⟨⟨Z536,(R Z7345 u40 40),Z536,Z536⟩,(R Z1843 u40 40),(R u56 Z2791 56),(R Z4991 u96 96)⟩,⟨⟨(R Z747 u16 16),Z7694,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2159,Z3351,(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5736 u62 62) u96 96) u126 126),Z87,Z87⟩,Z1409,Z2329,Z3735⟩,⟨⟨(R u72 Z383 72),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2532 49),(R (R Z4507 u62 62) u126 126)⟩,⟨⟨Z562,(R (R Z7437 u16 16) u80 80),Z562,Z562⟩,Z1868,(R u60 Z2962 60),(R (R Z5049 u62 62) u126 126)⟩,⟨⟨(R u84 Z923 84),Z7735,(R u84 Z923 84),(R u84 Z923 84)⟩,Z2205,Z3460,(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5841 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1442,(R u45 Z2393 45),Z3823⟩,⟨⟨Z459,(R Z6857 u40 40),Z459,Z459⟩,Z1755,(R u49 Z2591 49),(R (R Z4667 u62 62) u126 126)⟩,⟨⟨Z599,(R (R (R Z7460 u16 16) u64 64) u80 80),Z599,Z599⟩,Z1957,(R u60 Z3055 60),(R Z5106 u87 87)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z7773 u40 40),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2238,Z3540,(R (R (R Z5519 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z6327 u16 16) u80 80),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u93 Z1484 93),Z2467,Z3881⟩,⟨⟨Z499,(R (R Z7080 u16 16) u80 80),Z499,Z499⟩,(R Z1813 u103 103),(R u49 Z2682 49),Z4930⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2067,(R u127 Z3246 127),(R Z5166 u103 103)⟩,⟨⟨(R u93 Z1293 93),Z7830,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2258 60),Z3616,(R (R Z5560 u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5587 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1318,Z2270,Z3633⟩,⟨⟨(R u65 Z232 65),(R (R Z6343 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1490 93),Z2478,Z4104⟩,⟨⟨Z504,(R (R Z7195 u16 16) u80 80),Z504,Z504⟩,Z1820,Z2734,(R (R (R Z4964 u62 62) u86 86) u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2083,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R Z5220 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5678 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1365,(R u45 Z2304 45),Z3688⟩,⟨⟨(R Z298 u86 86),Z6630,(R Z298 u86 86),(R Z298 u86 86)⟩,(R u29 Z1565 29),(R u113 Z2514 113),(R (R Z4325 u86 86) u96 96)⟩,⟨⟨Z544,Z7379,Z544,Z544⟩,Z1849,(R u56 Z2841 56),(R (R (R Z5010 u62 62) u96 96) u126 126)⟩,⟨⟨(R Z773 u80 80),(R Z7706 u40 40),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2178,Z3385,Z5278⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5774,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1414,(R u45 Z2336 45),Z3756⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z6838 u64 64),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2553 113),(R (R (R Z4547 u62 62) u96 96) u126 126)⟩,⟨⟨Z569,(R (R Z7442 u16 16) u80 80),Z569,Z569⟩,(R u109 Z1905 109),(R (R Z2998 u124 124) u126 126),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨(R Z960 u20 20),(R Z7743 u40 40),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2218,Z3488,(R (R Z5455 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6295 u16 16) u80 80),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u29 Z1469 29),(R u109 Z2412 109),Z3832⟩,⟨⟨Z476,Z6864,Z476,Z476⟩,Z1761,(R u113 Z2613 113),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z611,(R (R (R Z7466 u16 16) u40 40) u80 80),Z611,Z611⟩,Z1972,(R u60 Z3066 60),Z5120⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7782,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u60 Z2245 60),Z3572,(R (R Z5532 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5606 u62 62) u96 96) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1330,Z2277,Z3649⟩,⟨⟨Z247,Z6519,Z247,Z247⟩,(R u29 Z1502 29),(R Z2486 u80 80),Z4140⟩,⟨⟨Z512,(R Z7266 u40 40),Z512,Z512⟩,Z1827,(R (R Z2781 u120 120) u126 126),(R Z4972 u87 87)⟩,⟨⟨(R Z719 u80 80),(R Z7580 u40 40),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u109 Z2122 109),Z3320,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5709 u96 96) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1377,(R u109 Z2315 109),Z3716⟩,⟨⟨Z318,Z6766,Z318,Z318⟩,(R u127 (R u93 Z1595 93) 127),(R u113 Z2518 113),(R Z4376 u87 87)⟩,⟨⟨Z548,(R (R Z7409 u16 16) u80 80),Z548,Z548⟩,Z1856,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7715,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2184,Z3434,(R (R (R Z5290 u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5796,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u60 Z1420 60),(R u109 Z2359 109),Z3761⟩,⟨⟨Z429,Z6842,Z429,Z429⟩,Z1729,(R u113 Z2558 113),Z4595⟩,⟨⟨Z579,(R (R Z7446 u16 16) u80 80),Z579,Z579⟩,Z1943,(R u60 Z3009 60),(R (R Z5094 u86 86) u103 103)⟩,⟨⟨(R u84 Z1017 84),Z7749,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2223,Z3498,(R (R (R Z5479 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z6311 u16 16) u80 80),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u29 Z1474 29),Z2435,Z3861⟩,⟨⟨Z488,(R (R Z6942 u16 16) u80 80),Z488,Z488⟩,Z1782,(R u113 Z2617 113),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z615,(R (R Z7472 u16 16) u80 80),Z615,Z615⟩,Z1976,(R (R u60 Z3075 60) u64 64),(R Z5141 u96 96)⟩,⟨⟨(R Z1170 u24 24),(R Z7798 u40 40),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u60 Z2250 60),Z3589,(R (R Z5536 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1349,Z2286,Z3672⟩,⟨⟨Z267,Z6546,Z267,Z267⟩,(R u29 Z1508 29),(R u113 Z2506 113),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z525,(R (R Z7300 u16 16) u80 80),Z525,Z525⟩,Z1834,(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z4980 u96 96)⟩,⟨⟨Z724,(R Z7609 u40 40),Z724,Z724⟩,Z2151,Z3333,Z5241⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5725 u96 96) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1406,(R u109 Z2322 109),Z3722⟩,⟨⟨(R u72 Z331 72),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u72 Z331 72),(R u72 Z331 72)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2528 49),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z556,(R (R Z7434 u16 16) u80 80),Z556,Z556⟩,Z1865,Z2946,Z5036⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2188,Z3454,(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u60 Z1429 60),(R u45 Z2383 45),Z3765⟩,⟨⟨(R u65 Z446 65),Z6850,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1749,(R u49 Z2587 49),(R (R (R Z4642 u62 62) u103 103) u126 126)⟩,⟨⟨(R Z588 u16 16),(R (R Z7454 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1948 u40 40),(R u127 Z3044 127),(R Z5103 u87 87)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z7769 u40 40),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2235,Z3531,(R (R (R Z5492 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R (R (R Z6319 u16 16) u40 40) u80 80),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,(R u29 Z1478 29),(R (R (R Z2460 u16 16) u40 40) u64 64),Z3866⟩,⟨⟨Z496,Z7002,Z496,Z496⟩,Z1799,(R u84 Z2664 84),(R Z4926 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z2000 u40 40),(R u45 (R u29 Z3125 29) 45),(R Z5157 u103 103)⟩,⟨⟨(R u93 Z1286 93),Z7818,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2255,Z3613,(R (R Z5551 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5653 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1356,(R Z2293 u124 124),Z3682⟩,⟨⟨(R u72 Z284 72),(R Z6609 u40 40),(R u72 Z284 72),(R u72 Z284 72)⟩,(R u29 Z1554 29),(R u113 Z2510 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z539,(R Z7370 u40 40),Z539,Z539⟩,Z1845,(R u56 Z2793 56),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),(R Z7696 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2164,Z3352,(R (R Z5260 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1410,(R u45 Z2330 45),Z3737⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6809,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2549 113),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z564,(R (R Z7438 u16 16) u80 80),Z564,Z564⟩,Z1869,(R (R Z2993 u124 124) u126 126),Z5060⟩,⟨⟨(R Z934 u86 86),Z7736,(R Z934 u86 86),(R Z934 u86 86)⟩,Z2211,Z3463,(R (R Z5432 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5845 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1447 84),(R u45 Z2395 45),Z3826⟩,⟨⟨Z465,(R Z6858 u40 40),Z465,Z465⟩,Z1756,(R u113 Z2602 113),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨Z601,(R (R (R Z7461 u16 16) u40 40) u80 80),Z601,Z601⟩,Z1961,(R u60 Z3056 60),(R Z5108 u87 87)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z7774 u40 40),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z2241,Z3542,(R (R Z5521 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6330 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1485 93),Z2469,Z4075⟩,⟨⟨Z500,(R (R (R Z7081 u16 16) u64 64) u80 80),Z500,Z500⟩,(R Z1814 u103 103),(R u113 Z2708 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u72 Z2069 72),(R u127 (R Z3258 u125 125) 127),(R (R (R Z5170 u62 62) u103 103) u126 126)⟩,⟨⟨Z1304,Z7840,Z1304,Z1304⟩,(R u60 Z2259 60),Z3617,(R (R (R (R Z5564 u62 62) u87 87) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5588,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1321,Z2272,Z3641⟩,⟨⟨(R u65 Z233 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R u93 Z1499 93) u125 125),(R Z2483 u80 80),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z507,(R (R Z7200 u16 16) u80 80),Z507,Z507⟩,Z1821,(R u56 Z2738 56),(R (R Z4968 u87 87) u96 96)⟩,⟨⟨Z696,(R (R (R Z7488 u16 16) u64 64) u80 80),Z696,Z696⟩,(R u45 Z2084 45),Z3317,(R (R Z5224 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1368,(R u45 Z2312 45),Z3708⟩,⟨⟨Z300,Z6631,Z300,Z300⟩,(R u29 Z1567 29),(R u113 Z2515 113),(R (R (R Z4361 u62 62) u86 86) u126 126)⟩,⟨⟨Z545,(R (R Z7400 u16 16) u80 80),Z545,Z545⟩,Z1850,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z5013 u103 103)⟩,⟨⟨(R Z774 u80 80),(R Z7707 u40 40),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2180,Z3403,Z5279⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5781 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1416,(R u45 Z2338 45),Z3758⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6839,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2554 113),(R (R (R Z4548 u62 62) u96 96) u126 126)⟩,⟨⟨Z573,(R (R (R Z7443 u16 16) u64 64) u80 80),Z573,Z573⟩,(R u109 Z1906 109),Z2999,(R (R Z5088 u86 86) u87 87)⟩,⟨⟨(R u84 Z971 84),(R Z7745 u40 40),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2219,Z3489,(R (R (R Z5456 u86 86) u96 96) u103 103)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z6305 u16 16) u80 80),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u29 Z1470 29),(R u127 (R u109 Z2420 109) 127),Z3854⟩,⟨⟨Z478,Z6869,Z478,Z478⟩,Z1762,(R u113 Z2614 113),Z4908⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1973,(R u60 Z3067 60),(R (R Z5125 u62 62) u126 126)⟩,⟨⟨Z1114,Z7783,Z1114,Z1114⟩,Z2246,Z3574,(R (R Z5533 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5618,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1336,Z2279,Z3654⟩,⟨⟨Z255,Z6534,Z255,Z255⟩,(R u29 Z1503 29),(R Z2487 u80 80),Z4144⟩,⟨⟨Z518,(R Z7269 u40 40),Z518,Z518⟩,Z1828,(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z4973 u87 87)⟩,⟨⟨(R Z720 u80 80),Z7591,(R Z720 u80 80),(R Z720 u80 80)⟩,Z2133,Z3323,Z5238⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1383,(R u109 Z2317 109),Z3718⟩,⟨⟨Z320,Z6770,Z320,Z320⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2521 113),(R (R Z4377 u87 87) u96 96)⟩,⟨⟨Z550,(R (R Z7412 u16 16) u80 80),Z550,Z550⟩,Z1857,(R u49 Z2895 49),(R Z5029 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2185,Z3437,Z5292⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5800 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u60 Z1423 60),(R u109 Z2360 109),Z3762⟩,⟨⟨(R u65 Z434 65),Z6843,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1730,(R u49 Z2576 49),Z4596⟩,⟨⟨Z580,(R (R Z7451 u16 16) u80 80),Z580,Z580⟩,(R Z1945 u40 40),(R u127 Z3038 127),(R Z5095 u86 86)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z7754,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2224,Z3500,(R (R Z5481 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6314 u16 16) u80 80),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u29 Z1475 29),(R (R Z2456 u40 40) u64 64),Z3862⟩,⟨⟨Z489,(R (R Z6944 u16 16) u80 80),Z489,Z489⟩,Z1783,Z2628,(R Z4922 u86 86)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1996,(R (R u60 Z3077 60) u64 64),(R (R (R Z5146 u62 62) u96 96) u126 126)⟩,⟨⟨(R Z1172 u24 24),(R Z7808 u40 40),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u60 Z2252 60),Z3591,(R (R (R (R Z5540 u62 62) u87 87) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5636 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1353,Z2290,Z3675⟩,⟨⟨(R Z270 u8 8),Z6574,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1532 93),(R u113 Z2507 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z530,(R (R Z7305 u16 16) u80 80),Z530,Z530⟩,Z1838,Z2787,(R Z4983 u103 103)⟩,⟨⟨(R Z745 u16 16),(R Z7689 u40 40),(R Z745 u16 16),(R Z745 u16 16)⟩,Z2156,Z3335,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5726 u96 96) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1407,(R u109 Z2326 109),Z3724⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z6786 u16 16) u80 80),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2529 49),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨Z557,(R (R Z7435 u16 16) u80 80),Z557,Z557⟩,Z1866,(R u60 Z2950 60),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R Z906 u20 20),(R Z7733 u40 40),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2189,Z3455,(R (R Z5419 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u60 Z1432 60),(R u45 Z2384 45),Z3773⟩,⟨⟨(R u65 Z447 65),Z6851,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1751,(R u49 Z2588 49),(R (R (R Z4643 u62 62) u103 103) u126 126)⟩,⟨⟨Z594,(R (R Z7455 u16 16) u80 80),Z594,Z594⟩,(R Z1950 u40 40),(R Z3049 u124 124),(R (R Z5104 u87 87) u96 96)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z7770 u40 40),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2236,Z3534,(R (R (R Z5497 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z6323 u16 16) u80 80),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u29 Z1479 29),(R (R (R Z2461 u16 16) u40 40) u64 64),Z3868⟩,⟨⟨Z497,Z7022,Z497,Z497⟩,Z1800,(R u84 Z2670 84),Z4928⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z7479 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z2001 u40 40),(R u127 Z3242 127),(R (R Z5163 u62 62) u126 126)⟩,⟨⟨(R u93 Z1287 93),Z7820,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2256 60),Z3614,(R Z5553 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5655 u96 96) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1357,(R u45 Z2297 45),Z3683⟩,⟨⟨(R u72 Z286 72),(R Z6611 u40 40),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u29 Z1555 29),(R u113 Z2511 113),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z541,(R Z7374 u40 40),Z541,Z541⟩,Z1846,(R u56 Z2794 56),(R Z5003 u96 96)⟩,⟨⟨Z750,(R Z7697 u40 40),Z750,Z750⟩,Z2171,Z3357,(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5745 u62 62) u96 96) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1411,(R u45 Z2331 45),Z3738⟩,⟨⟨(R u72 Z386 72),(R Z6810 u40 40),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2550 113),(R (R Z4521 u96 96) u103 103)⟩,⟨⟨Z565,(R (R Z7439 u16 16) u80 80),Z565,Z565⟩,Z1870,(R (R Z2994 u124 124) u126 126),(R Z5062 u96 96)⟩,⟨⟨Z936,(R Z7740 u64 64),Z936,Z936⟩,Z2212,Z3464,(R (R (R Z5441 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5855 u62 62) u126 126),Z139,Z139⟩,(R u84 Z1453 84),(R u45 Z2397 45),Z3827⟩,⟨⟨Z471,(R Z6860 u40 40),Z471,Z471⟩,Z1757,(R u113 Z2603 113),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨Z605,(R (R (R Z7462 u16 16) u40 40) u80 80),Z605,Z605⟩,Z1962,(R u60 Z3060 60),(R Z5109 u87 87)⟩,⟨⟨(R u84 Z1035 84),Z7776,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2242,Z3543,(R Z5523 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6331 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1486 93),Z2472,(R Z4079 u96 96)⟩,⟨⟨Z501,Z7131,Z501,Z501⟩,Z1815,(R u113 Z2713 113),(R Z4956 u86 86)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u72 Z2071 72),(R u127 (R Z3260 u125 125) 127),(R (R Z5176 u62 62) u126 126)⟩,⟨⟨Z1307,(R Z7847 u64 64),Z1307,Z1307⟩,(R u60 Z2261 60),Z3618,(R (R (R Z5570 u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5598 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1322,Z2273,Z3642⟩,⟨⟨(R u65 Z239 65),(R Z6503 u40 40),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1500,(R Z2484 u80 80),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z509,(R (R (R Z7201 u16 16) u64 64) u80 80),Z509,Z509⟩,Z1822,(R u56 Z2747 56),(R Z4969 u87 87)⟩,⟨⟨Z715,Z7496,Z715,Z715⟩,(R u109 Z2110 109),Z3318,(R (R (R Z5233 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5691 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1369,(R u109 Z2313 109),Z3710⟩,⟨⟨Z314,Z6725,Z314,Z314⟩,(R u93 Z1591 93),(R u113 Z2516 113),(R (R (R Z4362 u62 62) u86 86) u126 126)⟩,⟨⟨Z546,(R (R (R Z7403 u16 16) u40 40) u80 80),Z546,Z546⟩,Z1852,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z5015⟩,⟨⟨Z776,(R Z7709 u40 40),Z776,Z776⟩,Z2182,Z3417,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5789 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u60 Z1417 60),(R u109 Z2356 109),Z3759⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z6840 u40 40),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2556 113),(R (R Z4583 u62 62) u126 126)⟩,⟨⟨Z574,(R (R Z7444 u16 16) u80 80),Z574,Z574⟩,(R Z1920 u103 103),(R u60 Z3002 60),(R Z5089 u86 86)⟩,⟨⟨(R Z988 u87 87),(R Z7746 u40 40),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2220,Z3493,(R (R (R (R Z5462 u62 62) u86 86) u96 96) u126 126)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z6307 u16 16) u80 80),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R u29 Z1471 29),(R u109 Z2421 109),Z3859⟩,⟨⟨Z483,(R Z6877 u64 64),Z483,Z483⟩,Z1763,(R u113 Z2615 113),Z4909⟩,⟨⟨(R Z613 u80 80),(R (R Z7468 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1974,(R u60 Z3072 60),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨(R Z1119 u24 24),(R Z7786 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u60 Z2248 60),Z3575,(R (R (R Z5534 u87 87) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5619,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1345,Z2281,Z3656⟩,⟨⟨Z256,Z6542,Z256,Z256⟩,(R u29 Z1505 29),(R u49 Z2490 49),Z4164⟩,⟨⟨Z519,Z7272,Z519,Z519⟩,Z1832,(R (R Z2783 u86 86) u120 120),(R (R (R Z4977 u62 62) u87 87) u126 126)⟩,⟨⟨(R Z721 u80 80),Z7592,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2136,Z3325,(R Z5239 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5717 u96 96) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1389,(R u109 Z2318 109),Z3719⟩,⟨⟨(R Z323 u8 8),(R Z6771 u40 40),(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2525 49),(R (R (R Z4414 u62 62) u87 87) u126 126)⟩,⟨⟨Z551,(R (R (R Z7415 u16 16) u40 40) u80 80),Z551,Z551⟩,Z1858,(R u113 Z2933 113),(R Z5030 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2186,Z3451,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5805 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1425,(R u109 Z2362 109),Z3763⟩,⟨⟨(R u65 Z440 65),(R Z6848 u40 40),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1735,(R u49 Z2578 49),(R (R Z4615 u62 62) u126 126)⟩,⟨⟨Z581,(R (R (R Z7452 u16 16) u64 64) u80 80),Z581,Z581⟩,(R Z1946 u40 40),(R u127 Z3042 127),(R Z5096 u86 86)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z7755,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2225,Z3501,(R (R (R (R Z5486 u62 62) u86 86) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z6315 u16 16) u80 80),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u29 Z1476 29),(R (R Z2458 u16 16) u64 64),Z3863⟩,⟨⟨Z491,(R Z6984 u40 40),Z491,Z491⟩,Z1788,(R u60 (R u56 Z2633 56) 60),Z4924⟩,⟨⟨(R Z617 u80 80),(R (R Z7474 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1998 u40 40),(R (R u60 Z3078 60) u64 64),(R Z5149 u103 103)⟩,⟨⟨(R u29 Z1255 29),(R Z7809 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2253,Z3595,(R Z5542 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5641 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1354,(R Z2291 u124 124),Z3679⟩,⟨⟨(R u72 Z275 72),Z6578,(R u72 Z275 72),(R u72 Z275 72)⟩,(R (R (R Z1552 u86 86) u96 96) u126 126),(R u113 Z2508 113),Z4204⟩,⟨⟨Z531,Z7323,Z531,Z531⟩,(R Z1839 u40 40),(R u56 Z2790 56),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨(R Z746 u16 16),Z7692,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2158,Z3339,(R Z5247 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5730 u62 62) u96 96) u103 103) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1408,(R (R u109 Z2328 109) u125 125),Z3733⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z6791 u16 16) u80 80),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2531 49),(R Z4484 u103 103)⟩,⟨⟨Z560,(R (R (R Z7436 u16 16) u40 40) u80 80),Z560,Z560⟩,Z1867,(R u60 Z2961 60),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R Z907 u20 20),Z7734,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2198,Z3458,(R (R (R Z5420 u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1441 84),(R u45 Z2386 45),Z3774⟩,⟨⟨Z455,(R Z6856 u40 40),Z455,Z455⟩,Z1753,(R u49 Z2590 49),Z4652⟩,⟨⟨Z595,(R (R Z7459 u16 16) u80 80),Z595,Z595⟩,Z1951,(R u60 Z3054 60),(R Z5105 u87 87)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z7772 u40 40),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2237,Z3536,(R (R (R Z5501 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z6326 u16 16) u80 80),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,(R u29 Z1483 29),Z2466,Z3875⟩,⟨⟨Z498,(R (R Z7071 u16 16) u80 80),Z498,Z498⟩,(R Z1812 u103 103),(R (R Z2675 u120 120) u124 124),(R Z4929 u103 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7480 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z2002 u40 40),(R u127 Z3244 127),(R Z5165 u103 103)⟩,⟨⟨(R u93 Z1292 93),Z7824,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2257,Z3615,(R (R (R Z5557 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5661 u62 62) u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1359,(R u45 Z2298 45),Z3684⟩,⟨⟨(R u72 Z288 72),(R Z6617 u40 40),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u29 Z1556 29),(R u113 Z2512 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z542,Z7377,Z542,Z542⟩,Z1847,(R u56 Z2797 56),(R (R Z5004 u96 96) u103 103)⟩,⟨⟨(R Z771 u80 80),Z7702,(R Z771 u80 80),(R Z771 u80 80)⟩,Z2176,Z3359,(R (R (R Z5266 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1412,(R u45 Z2333 45),Z3739⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z6831 u40 40),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2551 113),(R (R (R Z4545 u62 62) u96 96) u126 126)⟩,⟨⟨Z567,(R (R Z7440 u16 16) u80 80),Z567,Z567⟩,Z1871,(R (R Z2995 u124 124) u126 126),(R Z5065 u103 103)⟩,⟨⟨(R Z957 u20 20),(R Z7741 u40 40),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2214,Z3465,(R Z5447 u86 86)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z6043 u16 16) u80 80),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R (R Z1462 u96 96) u124 124),(R u109 Z2409 109),Z3829⟩,⟨⟨Z472,(R Z6861 u40 40),Z472,Z472⟩,Z1759,(R u113 Z2604 113),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨Z606,(R (R (R Z7463 u16 16) u40 40) u80 80),Z606,Z606⟩,Z1963,(R u60 Z3061 60),(R (R (R Z5113 u62 62) u87 87) u126 126)⟩,⟨⟨(R u84 Z1039 84),Z7777,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2243,Z3564,(R (R Z5524 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6341 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1487 93),Z2473,(R Z4091 u103 103)⟩,⟨⟨Z502,(R (R Z7191 u16 16) u80 80),Z502,Z502⟩,(R Z1817 u103 103),(R u113 Z2719 113),(R (R Z4958 u86 86) u103 103)⟩,⟨⟨Z671,(R (R (R Z7485 u16 16) u64 64) u80 80),Z671,Z671⟩,(R u72 Z2074 72),(R u127 (R Z3261 u125 125) 127),(R (R Z5181 u62 62) u126 126)⟩,⟨Z1309,(R u60 Z2262 60),Z3619,(R (R (R Z5575 u62 62) u87 87) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17339 ok17339)
