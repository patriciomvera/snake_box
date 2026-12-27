import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s34646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 10066640918) (lf 57349)) (node (lf 11745468587) (lf 1144031966183538774) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 105564659515436) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899561) (lf 16845488142) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 15570108454) (lf 79791760605864921497911300)) (node (lf 105564995961000) (lf 1116991671687872528) (lf 105564995961000) (lf 105564995961000)) (node (lf 14027423944) (lf 123156980039726) (lf 14027423944) (lf 14027423944)) (node (lf 66528306159669) (lf 16846028880) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 2056371) (lf 9297933719155262193694) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 109964048269376) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 90169080578056) (lf 2072701) (lf 2072701))) (node (node (lf 10671546511) (lf 12214362166) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 9297933724652820332584) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 9371954912317672259668) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 6051198666989325418510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3457359) (lf 114359276273686) (lf 1335443)) (node (lf 11068532865973856010252) (lf 1135043458626453624) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 9371900847131911159852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 10403102742) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 136350381572163) (lf 127551268519974) (lf 9597722763)) (node (lf 64324987412501) (lf 1135012667535654928) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 9371810779537410097204) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 1130517868833275972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136283283) (lf 810742495423397932) (lf 9002947965552190685254) (lf 117110136283283)) (node (lf 12953559213) (lf 7896017198347805163550) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 117660629778496) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1098975075229401096) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 9150449844055423057960) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 9372063005305799114848) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 882783596853903374) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 1098968476816818212) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 1144001175226662928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 8264952088618760306734) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 1130537657895387172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 123158389325840) (lf 1062963873080770640) (lf 112711552835723)) (node (lf 1098981675319459988) (lf 1144030862041055248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 69827109511283) (lf 1130533262801600592) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10671546503) (lf 864786796906020910) (lf 9003074085033454960744) (lf 10671546503)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 141304224751809) (lf 7674737322161552801800) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 9298167911833444024360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 130851414065166) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 8707908128071660404772) (lf 4764852231)) (node (lf 131404458762415) (lf 1135001672419213328) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182422974478) (lf 109962840309806) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 140203773485231) (lf 138001864065092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 810734798842003486) (lf 129755660517446) (lf 96217938911367)) (node (lf 1007677) (lf 7822176178857304195102) (lf 1007677) (lf 1007677)) (node (lf 6510272597) (lf 112162400469046) (lf 6510272597) (lf 6510272597)) (node (lf 8121147497) (lf 630578717172793352) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220745) (lf 954862087988478004) (lf 1220745) (lf 1220745)) (node (lf 175926223028284) (lf 117658348077086) (lf 175926223028284) (lf 175926223028284)) (node (lf 778271) (lf 123158993305676) (lf 778271) (lf 778271)) (node (lf 3285391) (lf 792711609138135052) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 9371756731943835041836) (lf 7047028745) (lf 7047028745)) (node (lf 7986798663) (lf 16845471756) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 107762072190996) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1044917583901671446) (lf 1106053)) (node (lf 15772016811) (lf 15033983072) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 109962706092076) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425576) (lf 936833944174329870) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11342520455) (lf 3473789) (lf 966694) (lf 11342520455)) (node (lf 3691405331) (lf 900819985864507408) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 136351119769646) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 16846258284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 1144001175226966046) (lf 8707800059272789360708) (lf 14161191059)) (node (lf 1548349) (lf 7084333437505344225310) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 7822338327135587500096) (lf 680011) (lf 680011)) (node (lf 141304224719085) (lf 96766150361096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 1135014320695902262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 9150368779262130241576) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 9372062998708729348180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 675618011981463566) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3211609) (lf 8707745990788493377558) (lf 872488965)) (node (lf 95119232770189) (lf 1144052856904466556) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 9371909854331165917228) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 85222218448918) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 95662008287248) (lf 13960085584) (lf 13624270987)) (node (lf 11363716799950764785684) (lf 13422362640) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726246480931749908) (lf 7822338320538517733428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 1130537660042870852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283269) (lf 918828887084392492) (lf 1153051260267364422) (lf 117110136283269)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 9298167925027583557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061709118554334) (lf 108860778528776) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9150485872852442087464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 139654889193596) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 78073244729358) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 1044931881579905060) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1008898681950502928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 7896026214343152943150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1269798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891447050372) (lf 1597456) (lf 140753327489132) (lf 918828891447050372)) (node (lf 65424633159703) (lf 1117015860944044048) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 9298276004821570879540) (lf 7986667543) (lf 7986667543)) (node (lf 66528440148023) (lf 1062977063663534184) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 14429642887) (lf 14429642887)) (node (lf 17114341567) (lf 7896125284738862252062) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 9298122893429356281928) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124410560) (lf 8560226073697495678984) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 30239724216359) (lf 1008918477656555596) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 9298275998224501112872) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130517864806744072) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 7674728318260832927758) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 1153049058962374692) (lf 9597689991)) (node (lf 855780697969082510) (lf 918829986595848208) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1712209) (lf 112161863598126) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 138004279984232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95668115988618) (lf 918821190502998046) (lf 13959610448) (lf 95668115988618)) (node (lf 11585104751533025017898) (lf 9371702681051725103134) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120885321) (lf 8265105215404137693238) (lf 8120885321) (lf 8120885321)) (node (lf 17181909236) (lf 1152998479547695112) (lf 17181909236) (lf 17181909236))) (node (node (lf 1269899) (lf 12080930868) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 9150593953745941037086) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 136353133035596) (lf 15101321375) (lf 15101321375)) (node (lf 3416479) (lf 11812306956) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289417) (lf 1117009263874179139) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 7822239236948668891180) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 936833944040112140) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 9933078548) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 140747554996246) (lf 1597573)) (node (lf 24741897609229) (lf 16644333688) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 138000521658388) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 110512261111941) (lf 3383707) (lf 140750642249766) (lf 110512261111941)) (node (lf 16308936883) (lf 1116992771199516688) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 8264961099116549947444) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 1153035866970128452) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 7895990176750040891422) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 9371864829330008408128) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 1062924286098194440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843393) (lf 918839882200670272) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 7822239234749645635624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 9371954913417183887446) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 738668406764765198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 936831193784647702) (lf 1409392645)) (node (lf 97318390243469) (lf 819741997224149008) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 136350985551916) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 11007123492) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1140957195) (lf 105564055535632) (lf 16376004724) (lf 1140957195)) (node (lf 103915996881045) (lf 954875276826345488) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 8265096207105371308084) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 936857584546742342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650327047) (lf 1008900885470511148) (lf 8781695128555888640080) (lf 30238650327047)) (node (lf 4362592303) (lf 8264961087021922041886) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 139650862661696) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 134149546344456) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 95119098552453) (lf 1144019866924638272) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 8265060171711282511912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 738675560167014408) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 891809492772634638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 108862657576996) (lf 7231862348606289805445)) (node (lf 61026049810447) (lf 1144006672784883728) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747527) (lf 9297978763947629002798) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 138004547862566) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 138551552344080) (lf 114362363281476) (lf 1171471)) (node (lf 11437512780695877238806) (lf 1135043453861691408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 8265006136212335362102) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 1130534364192292972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145171) (lf 13087653934) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 9298077834343338311710) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 139651399532616) (lf 6510338135) (lf 6510338135)) (node (lf 1157563659344150720) (lf 8707908112678497615880) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 56628540137479) (lf 13690830915) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130537656016338952) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 8560226076996030562318) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 108863462883366) (lf 13355835527)) (node (lf 1071961176731410574) (lf 1135002771930857488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436416017) (lf 116559910174766) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 16845766774) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 963857187447791646) (lf 15570223208) (lf 44531361898505)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 8120967241) (lf 9298167919530025418806) (lf 8120967241) (lf 8120967241)) (node (lf 2056315) (lf 78074452492296) (lf 2056315) (lf 2056315))) (node (node (lf 156136825651212) (lf 1135006070465912884) (lf 156136825651212) (lf 156136825651212)) (node (lf 1153027620231151792) (lf 139648580960286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 9372081008709192351820) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 114358605185036) (lf 3547567) (lf 3547567))) (node (node (lf 127554691563656) (lf 14362001443) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912455598217) (lf 9150404810258172526636) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1130537656284774412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3350935) (lf 1153035863748902932) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 936845489583292438) (lf 1597575)) (node (lf 11068316684945203691532) (lf 16913031292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130533258775068692) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3506559) (lf 1044949469739221030) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 918839882200645648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 8265006135112823734324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 2097403) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704687637) (lf 954870334661230632) (lf 1153051260133146692) (lf 5704687637)) (node (lf 499757) (lf 9297942726354516951070) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 9150539929242110165056) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 882802293115224072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 7379562412976084877352) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 9372062999808240975958) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 7305649321597894688782) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 11006165028) (lf 4630683653)) (node (lf 130304007577741) (lf 954849988058529808) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9372062976718496792620) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 891802896575283236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167521805) (lf 112163272884240) (lf 936856486444400708) (lf 5167521805)) (node (lf 1098981675319574692) (lf 1144026463994478608) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364884) (lf 117659824472116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 1130534361642156102) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256777044238822162438) (lf 1135001672419401772) (lf 1153051260938453072) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 7822338331533634011208) (lf 761941) (lf 761941)) (node (lf 141304358969569) (lf 8560172030501967134728) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 116559507521576) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 138000521560072) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 107761669537806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 11006820388) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 918828887084204048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449698319) (lf 7822284274044454305838) (lf 7449698319) (lf 7449698319)) (node (lf 8523735143) (lf 17181925414) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080514063) (lf 756694358199435294) (lf 13154304068) (lf 2080514063)) (node (lf 12282380438) (lf 6420223629252828135454) (lf 12282380438) (lf 12282380438)) (node (lf 122060220809366) (lf 109963377180726) (lf 122060220809366) (lf 122060220809366)) (node (lf 113038991888536552793096246) (lf 140754334629998) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 116558836432926) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 9371900864724097204300) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 9003074032256896827400) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 1135019264605519939) (lf 1384489) (lf 1384489)) (node (lf 4899512329) (lf 7084360466799689891884) (lf 4899512329) (lf 4899512329)) (node (lf 7047274567) (lf 1130484879725854732) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 90169885884436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541129293831) (lf 3342711) (lf 17181311014) (lf 22541129293831)) (node (lf 106114751783081) (lf 900818886352863248) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395921) (lf 117659421818926) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 13288824902) (lf 16309182643) (lf 16309182643))) (node (node (lf 1225023080250851340) (lf 13087522846) (lf 16375529588) (lf 1225023080250851340)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 1549304248956272712) (lf 139650191573046) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2072827) (lf 7231799291609604079624) (lf 2072827) (lf 2072827))) (node (node (lf 1288081172555022350) (lf 963870386754863158) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 7527046293573482151976) (lf 680003) (lf 680003)) (node (lf 17248821471) (lf 9298122900026426048596) (lf 17248821471) (lf 17248821471)) (node (lf 3260681) (lf 7674728317161321299980) (lf 3260681) (lf 3260681))) (node (node (lf 3154485291) (lf 1117010368419266646) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 7527136367765052981292) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915977) (lf 738675560569667598) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 90170020102166) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 882787994900414486) (lf 286727)) (node (lf 11611234443) (lf 15033172003) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9150449846254446313516) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 882790748645785614) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205152082650513412) (lf 3391869) (lf 15838576678) (lf 9740205152082650513412)) (node (lf 105564995944616) (lf 1135006070465789968) (lf 105564995944616) (lf 105564995944616)) (node (lf 15034097868) (lf 9150593962542034059310) (lf 15034097868) (lf 15034097868)) (node (lf 68727329415253) (lf 15570526312) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 1134993975838007326) (lf 9002902928456405270596) (lf 3422724115)) (node (lf 1400987) (lf 9371720695450234617886) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 9150485886046581620800) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675216444) (lf 8707601867903835865096) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966579351) (lf 1116992774085738550) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 7527055300772736909352) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 136353669906516) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 792714907807285262) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3539279) (lf 127553416003606) (lf 1597587)) (node (lf 97318390292645) (lf 1144050655733727352) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 8265105209906579554348) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 16845553686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 86865915133968) (lf 140753058463782) (lf 11476770955)) (node (lf 64324987297813) (lf 1144019866924613648) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 7896107282434980642868) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 1130531062973005892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 936857582063714374) (lf 12147925125)) (node (lf 16980123837) (lf 8264952079822667284510) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 9150548936441364922432) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 96766151016456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7527172394363048755240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 9372081019704308629600) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 891790796242862094) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 90167872634916) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 900812289282998288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 98967723868206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 137999716106276) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 286736) (lf 1071971072335528016) (lf 112711552835717)) (node (lf 1499191) (lf 14362001424) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 136351522422836) (lf 5839151127) (lf 5839151127)) (node (lf 69827109511255) (lf 1130537660848177232) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282224791) (lf 878307492130979886) (lf 1153055660595642472) (lf 12282224791)) (node (lf 12953575607) (lf 9298023791147809767454) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 9298113886230101524552) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 8560181037701221892104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412490009117514285188) (lf 954875276826345539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 9371954888128416448552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 891797947497889800) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 134149948997646) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 8781695104366632828964) (lf 2617434119)) (node (lf 131403519221903) (lf 1144008871808172048) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 9150485876150976970798) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773452463) (lf 138001998282822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 819744752982736926) (lf 13288521798) (lf 783713206178758790)) (node (lf 516147) (lf 8264898036627138740254) (lf 516147) (lf 516147)) (node (lf 8120885333) (lf 8265096208204882935862) (lf 8120885333) (lf 8120885333)) (node (lf 8121131113) (lf 792710509358055432) (lf 8121131113) (lf 8121131113))) (node (node (lf 10067542152) (lf 963869287243235380) (lf 10067542152) (lf 10067542152)) (node (lf 21475369022) (lf 9150548917749667250206) (lf 21475369022) (lf 21475369022)) (node (lf 8523603999) (lf 9150593979034708475980) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 78074720927756) (lf 3293443) (lf 3293443))) (node (node (lf 97318121808009) (lf 14228414548) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 7084369473998944649260) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 882790748511567884) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 114359142055956) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1062931982679588886) (lf 1138821)) (node (lf 15771984011) (lf 1135030262339436640) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 9150485875051465343020) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1044920335231418382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004103) (lf 3506557) (lf 2097190) (lf 13490004103)) (node (lf 7717969971) (lf 918834384642424848) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 138550143057966) (lf 5839167571) (lf 5839167571)) (node (lf 66528306044981) (lf 15973179502) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 8781587035567761784900) (lf 12013723795)) (node (lf 4362575925) (lf 7379481342685233922078) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 8265060184905422045248) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224719037) (lf 9127116808) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1581215) (lf 1144014371850010678) (lf 1581215) (lf 1581215)) (node (lf 97926090784102505085681668) (lf 9297942731852075089960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 9372081013107238862932) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 82472901722126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7674737329858134196246) (lf 1409359877)) (node (lf 130303739125925) (lf 774706000279355408) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 123156845821996) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 140754333909014) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 98966985670672) (lf 15570698344) (lf 13624500363)) (node (lf 99517816152213) (lf 1117002666804314128) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 8265060178308352278580) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 138001863589956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087049461892) (lf 918841537910636588) (lf 1153055658313941062) (lf 954862087049461892)) (node (lf 1135012671898681516) (lf 7084369466302363254814) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810525) (lf 9371954901322555981888) (lf 1810525) (lf 1810525)) (node (lf 1153061709118554302) (lf 114358336749576) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 9371846801737359360040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 698134917183275016) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 140747018125326) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 1098975077108449316) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 11274616848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 2056230) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112161729912970) (lf 136347495456784) (lf 140753461706862) (lf 112161729912970)) (node (lf 11437260579116744491030) (lf 16643981328) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426781003799) (lf 9372080995515052818484) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 1130533264412213352) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429905047) (lf 1008901980485607470) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 123158724870216) (lf 16980353229) (lf 16980353229)) (node (lf 9482770506747171569856) (lf 8707800026287440527368) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 30239321546759) (lf 1008918479804039244) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436416071) (lf 9372080988917983051816) (lf 5436416071) (lf 5436416071)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 1153029266276384782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1071946879187402788) (lf 10134560903)) (node (lf 1071961176731410602) (lf 954858784151683088) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 6510223437) (lf 9150503890549486485550) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663150) (lf 138004548419692) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95668115988614) (lf 918841536971112478) (lf 17181573200) (lf 95668115988614)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 117659958689846) (lf 6510256201) (lf 6510256201)) (node (lf 16712106216) (lf 6051171642093026263048) (lf 16712106216) (lf 16712106216))) (node (node (lf 156134677839884) (lf 12080144436) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559217) (lf 9371954882630858309662) (lf 12953559217) (lf 12953559217)) (node (lf 17114587351) (lf 138552156323916) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 936845488912203788) (lf 3449251) (lf 3449251))) (node (node (lf 96768365985928) (lf 1117009268907638868) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912455614601) (lf 7896026213243641315372) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1130531059214909452) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 17181081620) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 11812388886) (lf 1138823)) (node (lf 59926403964965) (lf 16643981379) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 112161729380396) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 10403086356) (lf 1925227) (lf 1925227))) (node (node (lf 13490266249) (lf 3408255) (lf 936857579513495590) (lf 13490266249)) (node (lf 12282388627) (lf 1135007169977434128) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 1269878) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 900827139132686376) (lf 8707908145663846449220) (lf 1220629)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 7896161332227578953792) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 1098953083654029320) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15033958558) (lf 954868679756480547) (lf 15033958558) (lf 15033958558)) (node (lf 117111747322053) (lf 8264961092519480180776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 136353804124246) (lf 1876131) (lf 1876131)) (node (lf 3293463) (lf 792723703900438542) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 1153035863883120662) (lf 2483134469)) (node (lf 130304007577765) (lf 864777994168942608) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 138550008840236) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 11006861348) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3020005387) (lf 105557613084688) (lf 1441910) (lf 3020005387)) (node (lf 134702859460773) (lf 13690830864) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 116560312827956) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1130517868967493702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836371463) (lf 11544059948) (lf 1044949470678941776) (lf 47830836371463)) (node (lf 4362592287) (lf 100066161770526) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 9298276011418640646208) (lf 794717) (lf 794717)) (node (lf 141304359002361) (lf 17180983304) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 112161460944936) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1130493675550572552) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 936845489046421518) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3211625) (lf 114360215797796) (lf 1105927)) (node (lf 61026049777679) (lf 810742494416699408) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 9371765740242601426990) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 138004682096678) (lf 8523735147) (lf 8523735147))) (node (node (lf 17043571204107) (lf 139648916504592) (lf 127556503011396) (lf 17043571204107)) (node (lf 104465887019158) (lf 1144050653250650128) (lf 104465887019158) (lf 104465887019158)) (node (lf 122609976533143) (lf 105565330604086) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 1116988373152940067) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325167) (lf 9371864810638310735902) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 9372081006510169096264) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 9003056017858387312648) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 13691805772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 95669054717996) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 137997837058056) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 8707800029585975410702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3228023) (lf 114361021104166) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1144009971319816208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 9150539919346505515054) (lf 6510223377) (lf 6510223377)) (node (lf 111830139851395719213236274) (lf 17181925552) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361882121) (lf 963877533244899358) (lf 17181769832) (lf 44531361882121)) (node (lf 2056381) (lf 7379472335485979164702) (lf 2056381) (lf 2056381)) (node (lf 1549291054145634376) (lf 9371954895824997842998) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 8559928836122088685576) (lf 1024123) (lf 1024123))) (node (node (lf 1279072875734794252) (lf 1144013272338382900) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 565315) (lf 9298275992726942973982) (lf 565315) (lf 565315)) (node (lf 6510338129) (lf 8265105231896812109908) (lf 6510338129) (lf 6510338129)) (node (lf 3383707) (lf 129751768203276) (lf 3383707) (lf 3383707))) (node (node (lf 127555161366664) (lf 14362001475) (lf 127555161366664) (lf 127555161366664)) (node (lf 128106595131529) (lf 9297978762848117375020) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 137998105493516) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 8707908119275567382548) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1044931880640380950) (lf 1204363)) (node (lf 11068532865973856059428) (lf 17046986878) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 116559775957036) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1130534358286712852) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3539327) (lf 140751447654438) (lf 2885787659)) (node (lf 1482805) (lf 954868679756480528) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 105565196386356) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 891820488761327684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 11275624488) (lf 140750642659396) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 9371729702649489375262) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 891809492369981448) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 1008911876090232867) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 7527136365566029725736) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 136354475212896) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 8560027918612425900046) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 882795691481808932) (lf 4630814725)) (node (lf 103915460010125) (lf 10603446288) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 9372080991117006307372) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1130512369127571492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 116553870237712) (lf 936857585956028486) (lf 42334217707533)) (node (lf 1098981675319574676) (lf 14227767312) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098995421161226388) (lf 9371909858729212428340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 140750777180230) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546515) (lf 1144008874291871788) (lf 1153052360450097232) (lf 10671546515)) (node (lf 8523341879) (lf 7379562407478526738462) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 112163608428616) (lf 8389369933) (lf 8389369933)) (node (lf 141304358969537) (lf 8707745983091911983112) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229502117) (lf 1117002666804314179) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 9371900844932887904296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 10402988040) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 108861181181966) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 17181212708) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 954857684640038928) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449665551) (lf 8265006131814288850990) (lf 7449665551) (lf 7449665551)) (node (lf 69826438291503) (lf 1441947) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3154255887) (lf 878294296917508126) (lf 17181474884) (lf 3154255887)) (node (lf 12752183446) (lf 7084306415907579953182) (lf 12752183446) (lf 12752183446)) (node (lf 118211594469526) (lf 9150485880549023481910) (lf 118211594469526) (lf 118211594469526)) (node (lf 2039929) (lf 138005084815476) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 864790088998453300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028284) (lf 9150539910550412492830) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 8265105227498765598796) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 1153051256106614792) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7896017206044386557996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 96766419492876) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 9932423188) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 13153894438) (lf 40133315338247)) (node (lf 106114751766697) (lf 918833285130780688) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 9150548926545760272430) (lf 53331750363153) (lf 53331750363153)) (node (lf 1126034063570387122) (lf 16845946950) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1225023080250851336) (lf 1116982328389730334) (lf 17181868148) (lf 1225023080250851336)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 1549304248956256328) (lf 9372080996614564446262) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2089211) (lf 8559964864919107715080) (lf 2089211) (lf 2089211))) (node (node (lf 1288081174635470870) (lf 963870381587324982) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 8264916056523206393896) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 9371909876321398472788) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449))) (node (node (lf 3020251147) (lf 1135024764781297750) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 7822284272944942678060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 96767426281486) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 7305649325995941199894) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 891795194289373206) (lf 548871)) (node (lf 15772000427) (lf 15033720928) (lf 15772000427) (lf 15772000427)) (node (lf 630859) (lf 9371810775139363586092) (lf 630859) (lf 630859)) (node (lf 136904835670185) (lf 1130511268139532302) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9740205152083120300038) (lf 3416479) (lf 15972810790) (lf 9740205152083120300038)) (node (lf 1466419) (lf 1144013269854748688) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 9298167915131978907694) (lf 15034097864) (lf 15034097864)) (node (lf 68727329415221) (lf 16846225512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 1153030369411907652) (lf 10134659219)) (node (lf 2056363) (lf 6641611579735509680158) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 9298059838636526469184) (lf 778315) (lf 778315)) (node (lf 14020088513050138345532) (lf 9002749773083725561864) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 8264925063722461151272) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 138552693194836) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 81373390077966) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 10067296278) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1144050657881211000) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 117659287601196) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 891797948437413910) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 107213658325008) (lf 13154779204) (lf 13624254603)) (node (lf 11363464594523139899412) (lf 918844280247222288) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7852433429) (lf 109963242962996) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 1130533261996294212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295408773) (lf 864785697394393132) (lf 1153035867104346182) (lf 14295408773)) (node (lf 12685058221) (lf 98966650126366) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 123158187999296) (lf 2056395) (lf 2056395)) (node (lf 141304358887647) (lf 140749300629512) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 7822320299542938452008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 138555109113976) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 936826793187655694) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 140748494520356) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 918826688060915728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9297969756748374245422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 11812429862) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 94567463469188) (lf 1335312) (lf 114361021415504) (lf 94567463469188)) (node (lf 30239992635415) (lf 1117010363385823248) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667591) (lf 138550545711156) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511223) (lf 140751448268880) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708439) (lf 918829986596020270) (lf 140753058578536) (lf 14429708439)) (node (lf 12953575599) (lf 9371810767442782191646) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 9371900862525073948744) (lf 16980386013) (lf 16980386013)) (node (lf 141303956119745) (lf 891787500929466376) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8412526037914533249156) (lf 954875284275494988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 136350717116456) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 9530425358) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 9003056033251550101540) (lf 4764917767)) (node (lf 131403384971407) (lf 810743593928343568) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407022094) (lf 9371846805035894243374) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017663206) (lf 114361021718608) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86871016292486) (lf 900806791725080606) (lf 127557308317776) (lf 86871016292486)) (node (lf 516139) (lf 92369580261406) (lf 516139) (lf 516139)) (node (lf 6510272585) (lf 116560447045686) (lf 6510272585) (lf 6510272585)) (node (lf 141303956283625) (lf 76974940848136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 1302683) (lf 1302683)) (node (lf 21475369020) (lf 9371909846634584522782) (lf 21475369020) (lf 21475369020)) (node (lf 15101321431) (lf 9298167931624653324364) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 7674485122781442850828) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289445) (lf 14227767363) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 7379517379178834346028) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1130511268005314572) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 127553281785876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1071939182068547606) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9371846803936382615596) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 140747891392526) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11342520453) (lf 3539325) (lf 936856480001851430) (lf 11342520453)) (node (lf 12282405043) (lf 954863182198259728) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 139649654702126) (lf 14430150867) (lf 14430150867)) (node (lf 66528305913909) (lf 16846274670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 9002947964452679057476) (lf 14161207443)) (node (lf 4362575917) (lf 7527055295275178770462) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 112163071557696) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 936823494652772360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1843359) (lf 900825489529700416) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 9371729708147047514152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 123159664394326) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 7305586271203111387150) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3293529) (lf 891795197510860822) (lf 2483101701)) (node (lf 130303739125901) (lf 783713199668314128) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 9298167914032467279916) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 90170355662884) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7453250302387237781643) (lf 98960543219728) (lf 15839133804) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 1135017065582231568) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 112162266251316) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 140750642962500) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 954857684640227372) (lf 140750776877126) (lf 1237015)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 136352327729216) (lf 6510321749) (lf 6510321749)) (node (lf 1153061709118423230) (lf 127552476479496) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7822338313941447966760) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 698136016694919176) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 11812323342) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 140749300858916) (lf 13221666949)) (node (lf 1433647) (lf 1116985074618007568) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 100067235512366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 138001863180326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 138549404860432) (lf 17181311094) (lf 918828891447050372)) (node (lf 11437512784544503578662) (lf 16912449552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 1130534363923857512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488019) (lf 11677319203) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 112160789856286) (lf 12819292319) (lf 12819292319)) (node (lf 1135030266232471756) (lf 136352864600136) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1157564759124213952) (lf 936823497203253256) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 30239724199943) (lf 13690830883) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028807) (lf 7084333445201925619756) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 3506477) (lf 891790799464349710) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 1441830) (lf 13355786375)) (node (lf 1071953480082866318) (lf 11677319184) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5436448785) (lf 9371864819434403758126) (lf 5436448785) (lf 5436448785)) (node (lf 139654017630382) (lf 138004682637422) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 129757942218856) (lf 9346855575561)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 8120967253) (lf 123157516910646) (lf 8120967253) (lf 8120967253)) (node (lf 17181909224) (lf 639585916427550728) (lf 17181909224) (lf 17181909224))) (node (node (lf 156136825323532) (lf 1116991674574110772) (lf 156136825323532) (lf 156136825323532)) (node (lf 17248559293) (lf 136350046027806) (lf 17248559293) (lf 17248559293)) (node (lf 14967038111) (lf 139651667968076) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 140749300662284) (lf 3482023) (lf 3482023))) (node (node (lf 127555161366692) (lf 1135023665269669972) (lf 127555161366692) (lf 127555161366692)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857454854342) (lf 1130533258238197772) (lf 130857454854342) (lf 130857454854342)) (node (lf 3506491) (lf 7674728321559367811092) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 882802294054748182) (lf 1204359)) (node (lf 59926403964941) (lf 16912769148) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9150503889449974857772) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 16845537300) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812293645844612) (lf 3441023) (lf 108859570569254) (lf 900812293645844612)) (node (lf 16308953267) (lf 1144014369366392848) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7379562419573154644020) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 2056310) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3556941843) (lf 918826693899681832) (lf 1153049061109858372) (lf 3556941843)) (node (lf 499765) (lf 95668115193886) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 140746615472136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 954868685058244672) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 9150404808059149271080) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 138552827412566) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 90169483231246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8707908120375079010326) (lf 4630618117)) (node (lf 103915728511117) (lf 900806791724777488) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 139649520484396) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944442740780) (lf 16845668388) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1140957189) (lf 109955995164688) (lf 2097328) (lf 1140957189)) (node (lf 134702322458773) (lf 1117004865827602448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 9150539922645040398388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 1130531063107223622) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47832447049751) (lf 13087637548) (lf 1153049061915164752) (lf 47832447049751)) (node (lf 8523358271) (lf 9150404802561591132190) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 9372062987713613070400) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 7305793433487435923464) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517145063557) (lf 963880284506996808) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 9150503887250951602216) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 85221278269448) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 96766553669646) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 127554355527716) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 864785690750451728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747471) (lf 7379562416274619760686) (lf 7449747471) (lf 7449747471)) (node (lf 69826438324271) (lf 138005084799014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 17043571204103) (lf 139646432993296) (lf 129755526299716) (lf 17043571204103)) (node (lf 12752183474) (lf 1144052852273938448) (lf 12752183474) (lf 12752183474)) (node (lf 122060220809414) (lf 9150449851752004452406) (lf 122060220809414) (lf 122060220809414)) (node (lf 65427854778423) (lf 1130537662861443182) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118208171532423) (lf 1144009973803499566) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325151) (lf 7896161313535881281566) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 8265096220299510841420) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 1044909888260341768) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 1117004865827602499) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 9150368781461153497132) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140747891343368) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 1153035863346249742) (lf 3522863) (lf 3522863)))) (node (node (node (lf 891795199122014343) (lf 3252619) (lf 127555160834086) (lf 891795199122014343)) (node (lf 97318524526761) (lf 819754091852234768) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750395977) (lf 9371900848231422787630) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 13154607172) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 10940039198) (lf 15838658668) (lf 1224988445433233416)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 1549304248956272724) (lf 136351656640566) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1040507) (lf 8707529810309797806088) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 1144013269854871604) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9372062969021915398174) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 117661971955796) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 134149814779916) (lf 3178761) (lf 3178761))) (node (node (lf 1044931881915941000) (lf 14362894422) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035209) (lf 9371765739143089799212) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 140747891376140) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 1153049057888632852) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 107762206408726) (lf 1335435)) (node (lf 11068532857727317475340) (lf 17046683715) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 9150539918246993887276) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 85222217793558) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 10939293712) (lf 1062977062656868390) (lf 5033287691)) (node (lf 29140480991253) (lf 12885426192) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933397) (lf 9150449850652492824628) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 1130512371275055172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 13087604776) (lf 8560226107782356140102) (lf 12147925139)) (node (lf 1024061) (lf 7084360459103108497438) (lf 1024061) (lf 1024061)) (node (lf 1826971) (lf 9371900858127027437632) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 936845488643768328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 8265006128515753967656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 138553498501216) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 96766553014286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 1044925280483065892) (lf 9463472261)) (node (lf 130304812884133) (lf 1116979577059786768) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 7822230230848925761582) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1044925283906158628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167751181) (lf 117653516083216) (lf 1044943977013116998) (lf 5167751181)) (node (lf 1098977826827436180) (lf 1117009263874179088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 123157382692916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 140754334302278) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159251) (lf 810743594935025710) (lf 1153055658985029712) (lf 12282159251)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 9371864833728054919240) (lf 761933) (lf 761933)) (node (lf 141304358772929) (lf 882780301674709000) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229436549) (lf 1117002671837872200) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 123156577386536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 16845438984) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 114358739402766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 8707745998485074772004) (lf 1543626759)) (node (lf 97318524510351) (lf 11543085072) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879407054918) (lf 105564793733166) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 1441915) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154370575) (lf 774708756708950046) (lf 114362497499206) (lf 3154370575)) (node (lf 516157) (lf 7379454321087469649950) (lf 516157) (lf 516157)) (node (lf 122060220711062) (lf 7822338321638029361206) (lf 122060220711062) (lf 122060220711062)) (node (lf 66528440393833) (lf 17181925494) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237141) (lf 918833290969448500) (lf 1237141) (lf 1237141)) (node (lf 175926223028284) (lf 9371900839435329765406) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 117661435084876) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 1153055654153191432) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 963886879429279828) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094345) (lf 98967589650476) (lf 7047094345) (lf 7047094345)) (node (lf 7986864231) (lf 138000521592844) (lf 7986864231) (lf 7986864231)) (node (lf 3506485) (lf 11812372500) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 13288128550) (lf 9740061023700435124228)) (node (lf 97318457409704) (lf 954862082686615568) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709085556937) (lf 9298122879135705120814) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 13959913552) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250834952) (lf 1116979577060089886) (lf 2097270) (lf 1225023080250834952)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 7527172407557188288576) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8707538817509052563464) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635470862) (lf 1008906383028650038) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 123159530176596) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 1153035863212032012) (lf 3326217) (lf 3326217))) (node (node (lf 7181017131) (lf 1135024762163740739) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 7896071249239915102252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 138000521609230) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 8560027923010472411158) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 936831191234166806) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 15033172035) (lf 11745452171) (lf 11745452171)) (node (lf 876619) (lf 7822320301741961707564) (lf 876619) (lf 876619)) (node (lf 1117020816129425608) (lf 1130512367651176462) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205152083120300036) (lf 3441021) (lf 16375513126) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 864791188308672528) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 9371954891426951331886) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867093) (lf 15838961772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 6715398556030482104350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007711) (lf 9371846814931498893376) (lf 1007711) (lf 1007711)) (node (lf 114852565098911132447113276) (lf 1153011673687425032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579343) (lf 1135007169977540662) (lf 14966579343) (lf 14966579343)) (node (lf 42336097181701) (lf 95668786282536) (lf 42336097181701) (lf 42336097181701)) (node (lf 942181) (lf 139652204838996) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 6051207674188580175886) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3490135) (lf 17181098006) (lf 1089541)) (node (lf 130304007577771) (lf 1144052854756982908) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 9150548925446248644652) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 1130531059885998102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 94568939094032) (lf 13288996934) (lf 11476787339)) (node (lf 11363716799950764785700) (lf 954873077803057168) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 1130534361507938372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295670933) (lf 918828892922937388) (lf 1153049061244076102) (lf 14295670933)) (node (lf 16980091061) (lf 9150395795362336374814) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 9150593972437638709312) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 107761266884616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 109962437656616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 139654620758136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 1044913185855160334) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11812503588) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 954855485616750608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 7822239238048180518958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 16845766694) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112159649513604) (lf 548880) (lf 140751448440912) (lf 112159649513604)) (node (lf 65424633258007) (lf 15033171984) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839052823) (lf 139650057355316) (lf 5839052823) (lf 5839052823)) (node (lf 66528440279095) (lf 140754334384208) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 12282159239) (lf 963865983540641827) (lf 140753863884916) (lf 12282159239)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 9150548940839411433544) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124410592) (lf 1153030365385375752) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526040113556504708) (lf 963882483530252364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 138549740404776) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 936833943771676680) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 17181032462) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 1044925281423130660) (lf 4765048839)) (node (lf 131404458745999) (lf 819750793317302288) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879004368910) (lf 8265060175009817395246) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 138002669371472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667109314694) (lf 900827138461597726) (lf 134154378182736) (lf 95667109314694)) (node (lf 1007679) (lf 9150341752166807830558) (lf 1007679) (lf 1007679)) (node (lf 8120967255) (lf 9298113876334496874550) (lf 8120967255) (lf 8120967255)) (node (lf 140754200461544) (lf 8559919828922833928200) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 12953575601) (lf 123155906297886) (lf 12953575601) (lf 12953575601)) (node (lf 17114603743) (lf 9371954907919625748556) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 81373255860236) (lf 3350935) (lf 3350935))) (node (node (lf 128104447385737) (lf 14228676692) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 7527091331768779194412) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130512367516958732) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 129752305074196) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 82471291240470) (lf 1335429)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 7896125292435443646508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117020816129196200) (lf 137998641709076) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13490004101) (lf 3359103) (lf 1062957271447273510) (lf 13490004101)) (node (lf 12148170899) (lf 12214255632) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 9372080992216517935150) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 16375832692) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 878297596123529256) (lf 936856482552086596) (lf 14161436819)) (node (lf 532541) (lf 7822203200455068467230) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 9150503900445091135552) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 1044909887320277000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15101075615) (lf 918839888039215168) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115941660810297348) (lf 8264952085320225423400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9150593984532266614870) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 675618017350172686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1153030366324899862) (lf 4630585349)) (node (lf 103915728511141) (lf 810734797835190288) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 9371954890327439704108) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 137999715450916) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 100066497314832) (lf 15973351534) (lf 1155085)) (node (lf 134702322573461) (lf 1144024264971190288) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 9371864822732938641460) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 140754334285892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327059) (lf 963864884028997667) (lf 8707908152260916215888) (lf 30238650327059)) (node (lf 4362592311) (lf 7896026205547059920926) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 138551351017536) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 129751499767816) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 7896125290236420390952) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 1130484879457419272) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 882802293517877262) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 107763145932836) (lf 13221798021)) (node (lf 25841409253391) (lf 1134999473395925008) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747531) (lf 9150404811357684154414) (lf 7449747531) (lf 7449747531)) (node (lf 1135037413527748780) (lf 127553751547942) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112161729912964) (lf 138546787147792) (lf 108864805060676) (lf 112161729912964)) (node (lf 11437512784544503578646) (lf 17046683664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038389123694614) (lf 7822284278442500816950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 65428660084791) (lf 1130537662458789992) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325175) (lf 9150503881753393463326) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 138551887888456) (lf 1826911) (lf 1826911)) (node (lf 1157564758855778496) (lf 1153035862943596552) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 56628540203047) (lf 13691543628) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528713) (lf 7895990184446622285868) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 1130533257969762312) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 1153030365788028942) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3228021) (lf 107763951239206) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 1116988373152940048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 8265096203806836424750) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 138005085290612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 954870333990141982) (lf 134155988795496) (lf 44531361898509)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 8120868937) (lf 9150593966940080570422) (lf 8120868937) (lf 8120868937)) (node (lf 140754200461544) (lf 792711608869699592) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 156136825651220) (lf 1135006073083625524) (lf 156136825651220) (lf 156136825651220)) (node (lf 17248559281) (lf 138549069316126) (lf 17248559281) (lf 17248559281)) (node (lf 17114587295) (lf 9372062994310682837068) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 107761535320076) (lf 3514795) (lf 3514795))) (node (node (lf 1044931881915941000) (lf 1135023667417153620) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 100067101294636) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 9002947938064399990804) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 891809493309505558) (lf 1335431)) (node (lf 59926403915789) (lf 16912449603) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9371864818334892130348) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1130531059751780372) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3473791) (lf 140750776483878) (lf 1138699)) (node (lf 16308920467) (lf 900825483422728208) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 7822284277342989189172) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320661) (lf 2097307) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3556941829) (lf 918841537642201128) (lf 9003074065242245660740) (lf 3556941829)) (node (lf 8389107765) (lf 9150368773764572102686) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 116561118134336) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 11812274184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 954868679756505152) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 9371765736944066543656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 139652339056726) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7231862345302922264590) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 96768029409316) (lf 2483200005)) (node (lf 130304812916909) (lf 918821190502694928) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 9298276000423524368428) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 1130511269615927332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3020038157) (lf 112155286855696) (lf 891820490170613828) (lf 3020038157)) (node (lf 846776247694688404) (lf 1135019264605519888) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 8265105214304626065460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 1130533262130511942) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777031044682629126) (lf 1135001675037114412) (lf 9003074071839315427408) (lf 10256777031044682629126)) (node (lf 4228309039) (lf 9297978755151535980574) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 9372081002112122585152) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 7674728314962298044424) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229469349) (lf 13423108168) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 9371864816135868874792) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 137997836402696) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 140749300678670) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 134151425392676) (lf 1543577607)) (node (lf 11142328842320922066958) (lf 900814488306286608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449698375) (lf 7527136368864564609070) (lf 7449698375) (lf 7449698375)) (node (lf 7449960495) (lf 16845291558) (lf 7449960495) (lf 7449960495))) (node (node (lf 25840603766799) (lf 139651063988240) (lf 130855037943876) (lf 25840603766799)) (node (lf 104465887019158) (lf 6346436652957855711262) (lf 104465887019158) (lf 104465887019158)) (node (lf 999917328870719638) (lf 9371810780636921724982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113039213253971786519593046) (lf 138004682162286) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 118209782210711) (lf 118209782210711)) (node (lf 9371810785588483047582) (lf 8265096195010743402526) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338079) (lf 116561923440716) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 1153049057083326472) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 1135019267223158860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 9297942734051098345516) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 698136016963354636) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 738671705299648532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3277175) (lf 134152230699046) (lf 1122313)) (node (lf 106114751783085) (lf 864790088797028368) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 8265105211006091182126) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 16845930564) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 10603749406) (lf 15972876398) (lf 10035389073414974177288)) (node (lf 1564843) (lf 7822194193255813709854) (lf 1564843) (lf 1564843)) (node (lf 1549304248285167688) (lf 138550679928886) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1007731) (lf 1153002877594271752) (lf 1007731) (lf 1007731))) (node (node (lf 1288063580368977934) (lf 864791194952532022) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 614467) (lf 9372080983420424912926) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 9150548947436481200212) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 17181016076) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 1117010366271782998) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 7379562415175108132908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 140754333827084) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 738672804811276310) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 108861718052886) (lf 1597579)) (node (lf 11068532865973856059404) (lf 1135043456478969976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 9298113870836938735660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 137998775926806) (lf 16040943819) (lf 16040943819))) (node (node (lf 9814001136676590682123) (lf 100066497421366) (lf 1099005860212703270) (lf 9814001136676590682123)) (node (lf 64324987412517) (lf 1116998268757737488) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 9298023803242437673012) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 936856485035114564) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408787) (lf 810742501865848876) (lf 8707800060372300988486) (lf 14295408787)) (node (lf 12953559221) (lf 7527082316872943042590) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 8265105220901695832128) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 1044931879700856840) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 105564391079976) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 139653010145376) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9529769998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1062939679260983332) (lf 10000343173)) (node (lf 130303739076749) (lf 1134993975837704208) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7896017207143898185774) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 123156241842192) (lf 140750777352262) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 1135023662652096528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 9298167918430513791028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040562678857908) (lf 1044949473161969744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 140751447965776) (lf 14429642899)) (node (lf 8523341871) (lf 7822284265248361283614) (lf 8523341871) (lf 8523341871)) (node (lf 1024093) (lf 7896161336625625464904) (lf 1024093) (lf 1024093)) (node (lf 141304224751841) (lf 1153029265873731592) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6641602578041397330052) (lf 1135017065582231619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 9150593959243499175976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 882790748243132424) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 127552879132686) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 891802894092255268) (lf 2617368583)) (node (lf 105015240155279) (lf 1116987273641295888) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322848423588385046542) (lf 9150449847353957941294) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13503584176538450182190) (lf 2056368) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 127556637229126) (lf 96217938911371)) (node (lf 499755) (lf 7527028273677414498334) (lf 499755) (lf 499755)) (node (lf 999917328870719638) (lf 8265060179407863906358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147509) (lf 6051162634893771505672) (lf 8121147509) (lf 8121147509))) (node (node (lf 1237129) (lf 918833285130903604) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 8265105202209998159902) (lf 175926223028284) (lf 175926223028284)) (node (lf 1040479) (lf 9371909871923351961676) (lf 1040479) (lf 1040479)) (node (lf 3260675) (lf 140746616127496) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241161) (lf 963886881576763476) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416009) (lf 9297969755648862617644) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 10403020812) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 936845489449074708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 13959299110) (lf 9740205138888510980100)) (node (lf 105564995961004) (lf 12080021520) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 9371909855430677545006) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867123) (lf 13959651408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 7674737355146901635140) (lf 1204243)) (node (lf 1466523) (lf 9150359766565317345310) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 7822320312737077985344) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 792723703497785352) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777367054) (lf 12215148598) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 9150359772062875484200) (lf 1663171) (lf 1663171)) (node (lf 17248821457) (lf 9298167936022699835476) (lf 17248821457) (lf 17248821457)) (node (lf 3358987) (lf 1153049057351761932) (lf 3358987) (lf 3358987))) (node (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 10403037198) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 96767089885206) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c197833b065a41bc36a8769064208048db85c90ede2b7c8d18371163e1cdc39d8b510c8a2d3c2ce86890d6e42c23b7c43120e51da60c883390b0e0cb416e8af515f62bcc56b839507260e5c80a8af702ba1dbc18f83710aa61da23b7c8dd15da071c08c81f507de3f7a3b4c5330e6e1cec2ba8b0115fe20f434387691106461a36ac1910b0e0b9c16e86d516062d4c3b98321236e18943b791d690cf3ebc80a818110cd405680c83e3202d3ebe7d781812029219e7d983e31f610b4619c8337065e03cc03c807b00aa014c1c1886705a202dc05780b9031a2cec56d8b0915e22cf423e8275099e47c67d9840b01c90b4643382d1065e03cc02d80550f0234928f3c891107546d620580ac9797047c092802490cf064402a805b00b201e407982d1016e0ce419b818b10ce1e0458948678672161c836481f8a8e12da3b9c5870daa2c0c5a985530a660c8422f91b7103e18948eb877311021c123c0c5530a66117c8f4881e8ee30df41e1476f8a0a140417382dd10cd1d764138574886b08048db8307086a14a433c810f0531161e13b827915ad133e2a1847d0889104e1908370880f21d43c042e38baa4752168c4070826141428082e705ba03cc03d805b00aa133c2c3877123e21c1419b833b05c60b7402b805900b6015400280011102222c3b9876f0fbe207c3ce82d108ca05bc36384a30cbe0e2c8da88648dab2dac0c58d2a8b0f161c209840307060cbc19d82dd01e601ec057805b00aa2f2c36a87710eba477e6b087351ad51d763ae91eb23be36723b5c891103d1b563b586d4979701ec209858708060e0c197833b015e2f2c8f3478d90d21e3242fc87510bd47ae6ce86431855479e3b58d67032234423b5cd9f0a86111423e8d508ebb15fc36bc54308891b566b38d710e863442284d16309e5133e03d84130b0e1b5425184070a12141428082e705c60b7426785b50b721b5c383888b0ede1e740b746d78a0a104c2c3807b0daa128c280832f06760cb416e80f300b601543b5816f0f2a1dcc40f84650ca21b5c37d875d0e62159c69246d78dae34c25e5c33923ce159c2b78b668ed70b8c28285090826101c2c384cf0b7201ec36a84a30a02100c1c18339066e0cbc19d832d05ba03cc03c80af00b601543b8816f0f2a1dcc40f84650ca21cac3b58bca98db1be438b46d5800a000427d916307151b3e43f8802899f01ec02b805900b60014000838d10061d6441484f9099e1b543678c6c8b0f015402d80f323d6101c20985050a0203cc2c351f1800a00042da862f071a47be42f88751009161e03d91e90b0d47b68d3883ca3d70004209807b000a13b41c588010eaa21948f685050a020b8c02b805923d547b620385050a020cdc19d86c70aea197c41f84650edb1db441047c9910a1f228f5c2d10fbe47a63b98873907615d2433c5750e0a209e8bc883c8fcb224444044cf85a21f942674587866e0cec171805700b2016c02a87df103e0b442c384648ebb1cdc39d8da48daf369c3a08da88b0f001400085dd0cbe219443387550eba2004439838d0716161c27086d68fcb209c42187e4a3cf1bec196872ca3cb18f42d351e384f20dc28f0c80910721ed25e5cbcb23be34440c58b52a3bf152c2254bcb9a6e323c5e58c3b04f2477619091b6a3b70014000838b23b313dc8b1c80310fe20a2657c7db10f61e62636c005000600041c6858922c620023cbc7690f2e05ba3b5c16f0ee21e643b587db055247646368c17176e34448ed8caea3b3476469b8643180947668ee86f90c86476461c51dd991e2f2c61d8ccb23b709e410091a2a3b3152c19186430e2a1a945f0472b8df61caa8ebcb770c862c0a8eac005000216bc1c685f723a7200c43f8852a3a305940b480e48ee302dc8ab80f909fa14043c4877108bd473e34483170e05473630c8646a3971f6c43d8886a39308041354611840219040d982428c1f183c2c58610a38f165c2ce8664a38b162c2c68664a387090418381a5050a0a9a8e0d159111546fe0578625236d46f64478880a35b0c548d651bb85fa09ca8dcc1a103460c1a3b8c771104546de1008246a36b21f440051b3881614a28d8c6f90652190c38c51878de6461a8d7c06f01c946b6379853f0d121c0a8d5c76d0f0e03e28d4c7f5234f22143cb51a5a31a0d728d1c1af064a09028d0c7f50fb322143ec519f86fe0e04294519d818606e4124519994ae2bcc8cc9192a337044c33e84b8a33303645795197851a46428cac0d9232715848ba519184020c94183518f8a7e05ba8c6d1790fe9462e12381af0501462614382cea30f14fc38151858b9a0ea23dcc7ad0cdb21f43dc466b8cd6165433640e981d2004c07547fd8ee21ff23eac7710fa9460e3aa88470b1146068c08720912f21ac44b5181912e1f4e43587d2a2ff0d4c1a287488f9f22443e7517d891a12e28bdc1b503e145e64428882a2ef01a40725175866645ce1b0917182fa45be3f9916d91221e828b5c17d22d322643d4c8430f51223e448888ea2cf0bb416a5165864a090a8b1c87d108d45861b0915f911e22443f9515d8662456e1878361016e1fec0b891598ede1e728abc0b702e2455607c91538f2e22143c25151a2a2305405c8a5ea2a302dc05e8ab486cb154c2ba436386ca0b741b1514f8a660c3c0b7514d8aae0ccc0bd514b8812110a8a4c46b1ad1) (ReplayFast.packedGroup 6 0x1ecc4348870a36b0a34183519985e214a28c9d19315061a1c53e51938d121a3455f480d8cda2142040c081101a21f43ba5097802a0ef2849c20104d1421602183a8a0e3179c304506f832e47840d6501786620d721c6c3730719405643e880ca02314542938444a01b065c0d4500b8bce181a33ac6fd0ce90f561b985af07aa0e32803c227060d19d633a8528a00b16bc1eb85f6a0071ac438a4fff880a14bc20f4fdf828a15b40c440cf8ade0d5439740cb8196002c0674faf88f203e27d4c547072611127d2c6fb0ad61cb27d1c33d01ba05f23b0c3310ec13e86356869b0b4d3e2618d862b0e09391618885310aa2387e2ba8e1d86c2383e42088430ff537ee37d83490ace1cf43964b958ace2e525e6c20104ee09ba5ccc6f90a921a8c38c4b958df61cf45bec3490e5d2c6e252816e8e2f152c38b4b0f809a0e923acc7770eaf001c3ac87569617187c2074adf8df61cb428b867a95bb15d439088dd911e20ea002c005000223724a1c6e1216521961a982d0908f170c1d145b18b6206a2415c34f0e55000e0018adc895f0fa4307400381e6016402d80032126000c02c805b00aa3e8c8388181212e0dbc2bf8192895712ac2578528878715c40c943bd80360392001c0f300b2000c83f42e3852a0c1a0bcc5470891000e02c805500063e7a03dc6ab0dd5000e02c805310b2000c84086e1211101e63b981788007014c0c080e5003a006c005882b1286098c12f885906fa000c03c807b00b22b7c42383c3077a056c2c583e305aa0a340e2907b210242141719038908f014c42c818102962e54376836f10ca211a56fc0530302039400e800b1056250c12f885906fa000c03d805900ee07c413c827510ca211c0a583c30b16071c4a0c28d05a9211e029818101ca006c8e888590f4205740ad84c109a61344294884703260f8c2bf86ed19b521962bd8192908f39344a08e0e90570164836476186220d82398d0e50dc243a2217c761105613da168c6fb0e6103ae1ac8192800703cc02b805900b60b44423900500ae0164803837d00ae016402a8053200638747c48e1f07c60ef421784350b1617ac806900f10ca402c00180eb01ce061c00580a915bd000e02c805700a62164804807900f609343708002908f211c5854b0d86f6067c02780249617016402d907c95bf0ea456bc48d0a5110be2bd842f08fd211e16880f300b241fc02c8055108e3e7a432c4310901211e1be82c300a6060407287a123a2002c00d815b09a6134483d83e3086a162c1d3842f1c9614a23c5c87f0f151d5618f81928cbf174402783a68007177400280030b5618542fb88510eaa211c43285890d9a197a404c83910110b461688ad715bb015c02c90009283128c4a04adb90521ebe43f87ae95af016402a8f9f12870604074485987d21ede2f484348ecf041c18342e38baa16bc001800105c617dc05d88590352100e3b387b6815b05a405642d185a2250c201818d0905250e079805920fd250605c91da91bb13dc8b1838e88070b4420184830afe015c02c901088070b44241857f0af615dc240840300b2016c84b440387d2014c02c82c311ba01e403d80551f4e3ea405c840291bb474407287a10036056c2688e590a511f96434882a8f4302a4072476f8fca1e82168c0f300ae016402a82d10ede2374803491186fa0ef246ec1811f491dbe0c68485082201e403d805700b2016c02a800500021dbc46e8f89200a098c1f4900d201216bc2ea838d10061d6442985f491bb016402a81811f3d1dbe02b805900aa3ffc0c08f9c85a302dc168443586fa0efa168c2d101e602bc21a8543070601e403d805900aa014c3b788dd088a102c0728fa491bb11f4488827517322b7418791928edf0164839805300b2015c02a83830ede3ffc46e85430afe15dc4888943040210944a091b69287016402d8053217e0df41de84d11c8e14a24a0c05b00a60bac179919f217e0efc2f5826a92232fdc1879198886b064c168c18b015e01e407982d1016e10d246ed1d11bf51b5615685cf0cee1af22c3c1b1004910d602a80570322161c02c8435090641ca21ac05500ae06442c383450586016436a832106e241cc02c805b236e109431d8641040209040cf8e451c8e41c4135830706fa17ac33287250b4e0a4421a46d580aa015c0c8858700b241cc0c8805500ae161c24286d516f9225e8f387a08dab016402d80770da9220e328826e8b0f09dc2c3827916f605dc29985570ee5219e22f88218eda1e9a3b9d1e90f411dbe267847d23e11da644b88208dab07cc1f4907088071b842eb91d485a303cc03c807b00ae016402d805500ee014c16886d506720cdc19780af08062cec56d8b09016e2bc41008275234641bc80a8b1d02ba064c05c8b3d08fa0e4c7ef8119167d100e05780b7080631544a08943179a02e462b8769072e1dbc0b281810276009410191b48807100c7d7886706f63ffc0c08145077a3ec2201c0af017206343b4837b02ca1dcc100827517322e744888b9b072e1dbc3c081810276100c05680248ee70dec0b28bf7124a2ffc5fc83970ede1e040c0813b0806009410380ac8ed31da4801476fa00e0f8c802476983023e8236ac0b706720cdc19d832d03161b5458d8aeb16162b64190819104f602e4589906f06e22c3439d8393162e13b458746d5816e062c05780b90672)) (q (ReplayFast.packedGroup 6 0x44243ec03510f916e62dc838ea4df170c1d352259a8e473c7ca520f8a8e482e25b851f0889417e26384c920bd473e829845320a112ce25991849a8f01b44884cdb9a8e04d466d516780da0f028abc5e70c15400e0b084b89fff15bc0c44e3b881602b271cce391c7614a27c4c7630f792c6e2df860a912316bc2fa4885a2ce0dc243ec41907a921ee2e483a690ef179c307860b0e72471243ac78d000d0f062f483c090db14cc58d486ba33e49ba3bdc3d10ef521a618c91568fcf019c3f3484f8636483a426c37b250d212e2f3887e9087019c90545b1832e16c2420c6f31f1120e637c9002906f11ac7ff47078de61c1a0d6c197035906ae0cb81aa87130dcc1c4438b86e60e2a1c8c3730721075e0cc81d687630dd41d841d38332074a38ec6f50e391c8e37a87228e3f1bd438f461184ea184241ac6f3239d1c0e37987028e0b1bcc38247218dea1c823ffc3d724491eae3ff87aa8f3f1ffc3cf47898ffe1e223f4c8430fd11fc642188408ebf1fc43af47658fe21d923bec7f10ef91d8e41c8762905b20e441648139072204a3c9c8390f25206e435881a8f0f21ac3c347db90f61f6a3e2c8850f891f0644287c09033221440c4673912219ca3f5c8910fd5027e448809e8fbf22443ef483390d221da3bfc8750efd1d4e43e87528ce721b43394589909e1622418c84d0b1120be42585888a1720dc28547ed9066142a3f5c82f0a151fa641a850a8f8b20c428542e98fda0ba23e1c7eb05d11f063f482e883ff1f0c0ff477f8f8207fa3afc7c503fd027e3bf809e800f1d7c003475b8eb6001a3a9c753000d1d8e3b180068ecb1d94003522b8e12171c915528d8bd60eea924c3cf24910b061be82c0a413067c90451e78dfa479a019c5b700653f7e0b28fde96170dfc58547178df21c5a7d1c5611f452c3e1bd8b0e96fb1bec5be484786f6211a088c167022119ee37e867a841b068410647298df61ca2396c6fb0e591cbe37d872e881f0dfc20741c7833e071a0e2c19f038907060cf81c08387067c0e143a586f60e921d5c37b0755188e37f86228e2b1be438a47138df21c4a388c6f90e210f061be83c08533068c14c4499870212620c4c16503111c6637c8718a30f0c748c343a786f60e9a1d1c37b07454a2e1a78fa4819f1bec067465f86f6197a8d8c54b23614a262ed900480c301840338f90a50f10cc1d3528585fa0bdc16a5283891a135290ec13b004940161eb900484971d3c351874c848b0914177824aa433018c0cc925324324872940c06d0869489601c9224a4ff17ac21a527d8c321912927c5c9249d465e1a591968f3b1e7417488430fd949ee2058448a4f320342fa52778ad62192802c039200a474c91252758eae203a912c3730b5e4892939c02f010549c68d4835aa4b30dd492c526f8cea14a408684988963042429444ad896212b2936c19904a6074a1c7c373071d07560cc81d4a4d70c9c18352698056020a933c0a50a5149960388770a46b151c25c4add8aaa2b7243fc1e90c15217643f885ca437016c08087e78592133490d92348f2322443f382e88ef31e444348778a48717a492152638202128c01c811a90f30c9415f40858b7e02123dfc59d0cd11b6619382b6877f0df42f483ed077d12fe36c88790f7d12ee25d850f097d4986190824087530dec1d4525f8b1a19a292ec51f0a32135292dc2fd04d1496626383b0a4af132436c524f86f6012492748039006128c43f882909f5495630a862ea4a7040409c522f8b32166c012520b86ea0b249059235245e204a928c7770105493e21f83a6887b10f42158528a487170c921524d808a031a925c18701c9492602d85e0a48f1c243a4524587ca182a43cc7f110f1212643f88490b1118362f483e50b861832112c0a101cd021e02280a3044a0312042c6190c9100060428001010d490e1f28606a4831864334523f8bce19a2914d2290c8948f68d387a2a47708241835239805e421291bc1990bc60b240ea5235833217940ea45e186ea178426283b0a46701340b15231846a0894183522f90721ef2916c519088548ae32392298b3a1ad2842c3730b7212841c744dd86fa0f9c84244db89b6145c26e5227891a1362912c4a3071d46161bd9184a44701148f8521f8592487a905c5e1099a0ec23bdd20b00b6215c04182db90721dea16cc2d905ea0b6a910c6b50522193a90fc199243b176c03181d487770df41dd521b827248663dd921790d21e42160c071077d0af616082ed057948568b4817aa42705142b684d88d7f1afc64f831b17b11afe188830b061a2f7a35cc5130a1a0d3c39641bf833e011c0df464f8d7e163c35c464b8c9e1634325521188fa150c226520f8de614ec05d8f890c56087c444c8890f9721ac3e5520d8d121a3468d520b8bb217da904c5d1038d12b62568528a40f0284062520586960b4a901c5a50049439e87390e4a403172421f864ea303096437a9180835317248e64033832e00cc10b81a8a1cf1b8c87351ff814203228fec6fb0df21d2a8fdc51b060d2f361a28bcca3f3039c10180a1049147de1bd85410a860eaa8fac89b0fdf0ba43ff87ee912b0b3c44a87e390f61f8a8f9c2430496080c06351f18142031a8f4c169018d479e247867aa3b702840724943928642aa8ebc1a1040600928eac0170b4d43e613087270ccd21c637190f88f67) (q (ReplayFast.packedGroup 6 0x4ee60209350a76f16fc956535184664d429dac3ad07f949162f49244a7671ee480653b184e609f29d7c03d01294eb613180e8a75705a40b29176a753158c0be53a78b56077c2fa4e098a7e0c743824de98a7e1c126ebc7cb0ff136b629f835c9b5736b46d580ed01de371a6d5cdab01e237a26d6cdad1bae03cc704487582ca064a08dc87502354e9606d8b10a72f172402183f1272d4e8e06c8dd6a47f186491f53a18e661c529cfc3cf07b23a6a9cec7330cc94da602593688103016c0409248a737179c3324001805200021d8c05b07614e662e49396a407059c0b485a324054e5e21883a6a45f059c0b4922ea72b015c929539386660d7a6f1d3930836105c6f153939bd2107474f48398a920c9c41c442f898a10bc2f05391817a05c29c7c12702c54e3627584ed15554e2e55d938989da2b2a9c3c38106fa135a3fbc5c90b8e12d23f1c32f05960d7c3f187f6a70b1bfc30f8528825304a435584ba82ab053c0aa8024a707155437a85330f894e0624684b6a6d30ad49b4537f86f60dfc221537d8d3a1abc2d3518183f2036c8c0537b8b2e162c35d537988020fe42f48770a3030cfc32e9180a6ef14cc9b752f386764bca9bac4730aa64dce299936f26e347b42ba47898f122112110c51f0a32136210ec22105be08729b7c319016e05c29b6c34706aa1d3a9b5c485088d40fe781906103be40fa9b4c5cf038d09c61a98fa484db09c417b826ca6cf4a14135536586a61cba9b1d15f0e3d4d3e2a2934ea6c31f3c12a535f8a6220d2427c1f9109d4d7624a8110a6b70c8c636535982960b5a9abc3410ac61c829aac7db054d4d4e856870921614d462e581c2a61b044c986534f8e8631b28fac6f50d8a0a1c8fa871e91070344441534d8b9607029a5c1c904a94d2614382a6a68f07042e785cb0e314bce2aa92f2908314ec42051cb8d22472a210c40508414d1639f93438d4a1c529a0c56705a14cfe3128718a67b1d8c418531d8ab64c7299dc67d230d4ce619a871ea66f223497d5335862e1a443815333869e1cb2998c28d05754cbe28c8448a65b17241d4532b825a0b6297ac56325e90d761ae918d0e094ca625c93278a3e1122992c3290e7e151438a5323824e12e28e5c31723961c0a0bfc3390aba04d4364817f059e1e963f187a4a64317341d3531f8922044283ac1db20e94c76361871ea637090498cc5cb03894c5e18e93158a7e189438253138e12090a988c1af05714c3e24684d6a61b19f415d422d845a0c1c14c858f25cd208641084629113222410d530b868245ac38f53098cba1c82983c6c50da6364a8e5d1cb05511da6390876908c54c1617e8242a607123425a530185ee090a97fc5370d0e1c0a97ec55f25e94bee3439186a37b46f438152f98fd2226297bc6d30e3d4bd619d92f38d8a1c7a978c2870f214bbe976841e82e704640b95157a38a455a976c81b0f354bae2e781c0a5d3103c294487b896a013443d52e78b3a1912972c12d05ad4b8e05e8afca5c31db422f4faf80e6244205dc0bb01ae05f47d788078f0e1e9a27dc4a309f61f9401c880725354766251803923b20e3a96fc5c525bb01040e1516787da459a922c5c324894b6e2e085c3222d04260848024a5b317940e9526b8d761ad4146926a8003000404152d7866e07e43e087d18fa2096296ac6e50c114b4e2b3872ca5a301c493f45b9894e16e23dfc5970f7d4b3e02381c2a59b1fcc1b052bf8ba24afa965c67705314b2602585cf056a0712963c04907494b162e8804f07552c2e0528b0aa5871fd41af52c18c420832000c00300014afe02783a89593094c564484d8b860fbc42644b3809a12ca426c04910994af640d87eca557170c95552bb8b821b9430352b980e61eda95bc5bd07194abe2f492aea56b049c15d52b38812188a958c28d05ad4abe1f482c0a55b17a430552ab87ca0e9a954c5cf03894a9e28684d8a54b162c21a52a3864a46da950c12722f94a7e09f8110a53b17140e1529b89460e3a94cc5d103894a5e17b8246a4eb17440e148118462070a1dfc06d077d019603284c7085f10bc408525982020264018837524ea0192912c06d0f6d474e03683ed0129473e02183f301292b262ed81df03a5113602c81df24d1111e223851108992b165628ac909c22af2835c36f032501960329258a0c71a542d3505f898e3fe2821c28d056d40f614a91e6a07708242d34ffb8c423fde051820c9faf417c7fd4f99a3a617c27cbc6ab09693e1e8e290709f03179c04ec5bf0c1101867ca806120a6114c7eb922480c30184912905308a6022c04e905087ab105c1ea409d88aa418c3b886e10bd641aa030d225078a02741f683f31fee3e447cc8f9700c217940af8f87098e0ec440887e502c213dc2518f809fef3fdc22990529fef489404e8fd787da414204ec09d1f2915ce2f084c50ae538ce2a287108f1b16ac2f8409d813a473a2b9c8110fca13e204ec09d207a48941f3903b078a15cc0b08fd68ae71ffc25188070fca057c27b8ff70992410a04ec09d1f29130e2f58770813b41548299225078a0f9c827815f00be06640b08ff91c660dcc7ec810100721ffc2518801100e1d4c3c687e5013a026493184fb09ee0c5429981710ae6130c94ac7eb0f29200e40187fea5270b242649218a523150425b528f8a86110a831c4550ee217ac83152878242) (ReplayFast.packedGroup 6 0xa2414580f5043e08642ef81cd0cae113c314802d013e4cf2a69c0d7067a50d2a68d1c1230d533e3e5879aa99b03447ff54cba7aa337aa64d3d518cd531e0dc91f0a98b469c8c7538187264e029b0c3310ec207e49b087f2a9871ad415d51efa3de18ba8b9c0d90ac245caa60d16d259952fe3fa8362a97b0af4a5dd27509754f963d5848b27c952e60968162a96f0cc41998b12a96b0c9417e82ab048152ce06b8b66a9630c9498654afa2da3e8a92fc58b24bd52b6a1b82fd261950dea1b8246a9530a04a5454ab851a4c32a54cc8119da2ef4a53c1c920d9462e8c582bca94b0bf417783032075528e06f8024a9430474012549f88620ff2a4ec6050ddd526e3a89480a9330a4433d54838bfe520aa4bc2b90576012c0e15495865e0d82a49d3ef032552469f78b66a8f72814a3d548f85221a6456f542ba8562d9aa46c3530e55522e8c68362a9130a3c01254878ade05040c45485941251faa41c6a90dd551f62b7947ca9034f9c0c9547f864a46448dc82910b4d51f60ae8188a8f728242d354798a8e0e4ca1284b482ef09541628176a8ef507419c879528eb45b40be5391863614ec3158705111645649c8420d8812102c106503ba37240ec1835473808e4a72a34c33128d151c61979432a8df01c41fe546da3520d8aa35c0d91f6551a61978c4aa8cf0a44183546581ae05f2a31c13502ed35569ea8d54a8c3505415f545f970a3e8c571545d860e46e410285a6a8b7036c06c8b12a8b301241d554578906431aa2ac0691ffd514e0e49078a8a310041fb806d0ee1513e3fa91a7289b5074615544b81b215840be54498ca2511e2b7835505a1511643294438cc6169aa20c55d285d50fe04981f2884311b4210543d840a4acaa1dc32f234950e68c381130cfa12eaa1bc0af27b150d62ae817ca8670d7ca18c7f5234e4f52a17c0d922e950b633092b2a85703640be5429840a188a408c0471021509e09a855d02f5509628f8442a8470e4ca10c1270975507e19783610fea469ca0ec53f26dd506e146941982860b5aa0bc3930975505617e8248a8270aac12448498d062122a08c113231d503e122824904020a02a06c1a50439502e14282baa81306bc0fa40bb867a02ea56ec6f515b946662a5919887630f241d853cd87c24f329d3c5db274d02061e7808090070f5c40153c58baa1e322d6c5ad27894d661a79358a62302240f551818abe4602985c56326154a6e1929310889b0f842264ac980b22b2237bc039253519ce37b867283ff066c0ff475f83361d7a3bfc19b0efd500613a9400a80f0c649c853fb8ac64fea97bc33b25ed4f7e19393dea7b30c749ec52b780764ada96cc06725b14b6e2df92daa66b14dc99a523987b248e22dcc0390b7121c637088708ef7172c3bd53cf855e4f3a93ac04f24e94d3e191934ea5bf079c96f5209809e4822a02c3490e59466637c8431084646646365403868245b42b1817b025a1362a00c3530cc647229c8c53d27214ffe29e835f23524e429fec65f249e09029fdc3410e3d4c3618e853f234e45e40b7930d230d4fe619381270d620aea97bc55b25ed4fde2b39332a7eb0c341ad53f38a724dba9eac53d27a94fc635584b8a7df0a349f053ed82860b62403c17d100e03ea08dc0990062046a9f5c8dd0e3d4fa61a58268a7cf15bc1aa872ca7cb101429a850aa7c7143428b93238d564c8a9f0c143069a0b4a9efc6a50e254f7617e82ed035e090a982c325260a0ae29edc31125fd4f6629f8170a7af190c38b53d5817205c29e9c5610e5a1ca41968651104205f27ffc3551ffd4f4602081e326a11dee023823f038d10ee214843b0a510ec601785af0bb2020c3bd87770eea1b3c80a838f09c60ec20c2c18506a603a29e7c10725954f362d792390dc63e629e5c03b0b7a0e3a7c9cf931f3a076c77753c98c324f1e2f58664a453171c91453c58bae1b742fb4e4f9d0e396c11985cb05e20bfc72782bb03814f0e2b8874ca4f349e40e94eb18d461c52710ce5b1d0e01147104e9ba7863ac41e98e9aa7870f1c1e58e9ea77316f49dc53c182be13629dcc03b2771243e01d85bd201924360b38169121a243c01251d5803247529dcc38d23c240329ccc3ef27314ec632280c30c8d496628e82f905fe148c33d87090e593a4e2d7838c9d170f8c9cc4e798bd619a23aec75d0e0936ee6dd8e5a9bff011c6ff4dbb9d0e36ec73c89dd1c5939e673c865103b208cc9a8800906060be48e893b09cf327740ec8e8b1c5a179c30c85bf05e20bfc0cf93510466012c00881c10c8e4df415d4e4f80964d4271ec04f26a136ee6dd8e869c6308e421c80ca9b7727746dacdb51b7538b67188dba9c4305a47104db19c5a36c46e54e319c92076c7184e2d9c5a393c0ed8e3c9c5b077c0f08e2c9b6b3a0c0ef8e489b6336d40ee8db09c4308e40624dff8b9608fc0e149dd82be05849dc8e9303b227746ff8e4893bb384c71081670a3a1454291816907e60fb425b8e7509ae39e425184c713be277404580249bff388403181991c261474291809500d201b46ff84d71cf2131c2f293c1272e493c73e8ddf079649629e0ce130a2a148c25b8e7509460f1c69f4e9383b2010c7108e131cea392403184a3011e4edc3078e790db60f1c2178e92a77f017492953b99d064ee472d53bd87ee02529dcc1d927724eee71881dd1c91)))) (q (q (ReplayFast.packedGroup 6 0x1ccc38a850d26ca0d4c3308663291e4f7c31f947a851752045e88da306a60a2c14682d70286064a145cbd119e20cbca408da304ba0c3c14592c3185a02dc5068a0b234e1f24a9593d527e64dbc6b28d7f0a561aac9f184bb09720af42e8848f034a087410c862503ee50b4a22428b97a252046d18a0d14160974a8a819306a65354a9786a929da195c145552f86a60594a2395298cc61984a3f548184ba2f44a40828d2a521a9419393f90576044c35c8c871b020c3c19885392a5b49c40b746b98e661ae438a55299b460d3c16a5481a8d20974a9386a5064e52046439529185e07e405b830f06c245743fa852b0f921c64312821eaa530c3c35291b12866359aa40d52704ba1ccca40552797a23672a91c2df04a95446a2d8fc68a0f45b406b81770a0e05f212ed49304b9526e1878331286551f66408d8d16ce3584a69921da47a4f528efc55d22e942be91e944a84bb2f44a8a91df293609746ce8839215e33cc6178d81065e479618782c4a15f0974a4042c586b646a49f9428ba8ee51f2144c1b5057909761b187f5234e1fcc3a883270e9e0d4c43a91b9061e547ca95951104ba39740c9828905164fe418382b72a4607dc10381b5065e48741628790851715bc8cf832706a646e417e82912a520a2c31b91e485170bf41938719285a549a144c56f233e39741b187f5234e0c3ca9587f3064e0d4c8dc952d27f20c1c15d82b72a4607dc104867d0d5e49d40e1832f26fa4d4c8528027008e01043c885d30cc60dcc2da8f691e2e0674144828b215e02c40018615267954b6193835305fa0a44a94826b0cc2169c9be863d0e3154a61a9866304d509763a883630fea469c187952b2a220c9c3a7828304ba54a438482baaa23469ca8f830f27aa1f24193951118221ac405b940caa530d8c3fa91a7061e54aca8f832706a621d48dc825d0e1218dc31e9529057954ae08981272a5554a6147829105fa21d40da8193290f0d4c2b7919f0b4e51dc331827284bb547c187832706a621d48dc87190d6254a4183820704ba521c15b81132a5705bc0b58539016e3062a43c875036a064c90ec56f290e3ffc8cf921caa530c9c38c887505fa50b40c99527864e0d4c8dc856f233e4df43319446aa331f248d383271856548405b951f0d62049ca06549b864a2f44a8a91df2a32526ca92d3d72a370c3c67694711ac1526e5e8949b1b455466187874f06a61d441008bd106c61fd48d393d510ea4644192820f1ac247ac8d886b1055a546a8efd1df04fe546485a552397da4fcc671552198564fcc6be551f8a961524a885519a8d20c3c1b087f5234e1fcc3a8827f1cba5462a06c719057a1894a065519990230ac0fc93f30f2254646be551d8d62505aa8cc28527f1477e5e8832523be368c3a793d7061e359ca188362a9531b246ad51df83264f9ca34830f06c21fd48d38751295206bca8c830f06c21fd48d393d517a2477aa8cc3252362190c35895192a37546c124551985fa0adc089951902dd546e05781712a3314e46be42c5830241b41629012aa2f0bdc12454afa95e1fcaa8ac6fb0df2368aa89d3e103254ffe18793feaa230c3c6aa93d527e63042a87c30f27a954365e081c91909542e1af87f3111e4bf2984c55f2611358e9ea8d62aa1313f438f54918666512a5e8cbd12922541e1889194a83f0cd4a27836097a32f441888c2b283e33b2a82c149076a136aa81d16d28954b96972817aaa03143c28f844aa9ff0d447ef54fd824e0a3ca7354fb843253e60d282bca9ef057c7ff541182be3ffc0c95315834652225e8d41117a20cd41269314a9eb0cd48d24883a6ae220c9d45411a822367aa79c0af29e31c148e093d8a8235044a49832f19d952168bc91a70a7e4f6438280af0c4a4a8aa08c31106c21fd4a088192a65f14349975411a34e0c44a08870117a20d4c37d816529de53b4a2386630cc25212a77c75127cd52c643a919697a332043b087f5234e2f44a265437a2f2469c192853f261a463c9ec91870e0a0bf408980af0cfa50da5e8cbd1066a0c441b087f529620c4419a83610fea45e499d91a7064a0bf429f918f27b253bc3824bd197a2367aa75c6ff040a0c1a0bbd16d0f9e05dc3c854658ac65192a6dc311298152de0a0921ca62b0c441b0853f064a083c3fa94db234e45e49ec93d5230e1c1404d85b30ebd308e034809497a34c54a75828d26b20c449f794b706c21fd48d38c2317a153aea34831106c21fd48d3944d262b4c549f7828d296e0c9418894eb06c153be08980af286f18948c55315832615bc1aa943701a206240ae9469064a0c441b087f5234e45e499d931505fa0aeaa1bd43719015316938918ea86f50dc3b08113062253143fa5437a88e1d8432894690fe61fd43e791a722f209640fb9315864a0c4499d82bd035e0a0498a9436a9db06ec35482bc98471fcc3fa916d234e308aa75d30d0fe946ae8d587a6984753aca69941d184553aea0e8afa97a350745e854e9a83a2fb2a73c13b263d53960969226a9c751a41b054e186b6537e8b7817aa9bb06bc0f6475f8c2e1d7c431862ea9b71fd43f986f3261a53661428790a9af0cf40be54d582ce0a3c8c854a38a7e0c74a68816ea8ef0384a5146578372048c15e462981b21584a3b409f81b60cdc0fc831b0de614fc05b8869283a1e543cd87cf0f221e1c3e5825504b2) (ReplayFast.packedGroup 6 0x3672ab3d41d0f2a45b4a698d8ca8eb19f4a68417786361bcc19e80d703f250743ca817719d92bee16f8c2d05be2bec19e80d70cfa51d23acc759010555966158b6b16ce50743ca916d28ca367aa3ad18728ea2202a68d4d12839551ea678218aa6f1e7ca9b4b6b867a0cfc5b555338a1a12daa97c5210a2612daa3ac56128e93bc60798ef0aa471e5419f916d28c951f62b7919ea0eb179c168503788da40da824c20104ea090a81bc0db01f13bfe77f904920ea3c7a77fceff03be078481b47698abe1da2a2fc339100d4f960a39204a7bb0bf41568242a60351943d488992611488e0768f1685bf0b7ca494bbfa44609a216fcbbf05be0c9413d93e506e206bc9ee870926020af29eec1af064a4f74a9753e5835e09ec19282f52a5d4c060b081ea9e134c041b84eff9dfe0774784528b87564b1402482408fa716642cf866485bf2efc16f8277064a0d141b8818b0e6e1f4a935d30b0d8a33b23e9cb672a4a367a16fc18b05be2ef229ad16d28bd0b7e5b382df177e1cdc19293d70a6a320441c8ced251635f46b0947d1b1a0b84a69855d27c914d65b38c8101ae0724a9942df85be0dbc5b38bbf0fa60b7c1b38c812696367c19e94650f46469c676828d177e0c949eb88390df235f46b080b90a6a05b408982b7057606ec11182310d3a377c93547d396ce0b7c1b78bbd1b3e2efc19293d70672320406b946503921e8c3d391a70fa63584a9193d4a6971a9437442df96ce0b7c192934b06d22504676534b86e20d0c67642df977a0b7c9a58d9b0d8a516c985534ba94e321a16fcbbf064a1a943a091b10e2a0dc429582f50576044caa380d11b3e0ce49d487a30f4e469c3e9816f2ac60b7c9a58c66aac702e40b65561863a4f52aafc65126ad554615b933baaa21e7c446933aaabb1b0c98555518226521618e918e977f549ca428d248eff124c34c94988eb71dfc3ad4ae3977e2b8aa97d52f03d55216a4295512ab70da485a555982be136aaa8c367290952c61a08563242b48549ab5493aa4e3492a42d5271a4a524c13b832506e252c4192949304ee0dc40c58d9d2aa2524c8e4820104d255646ce87470df61984331820104d201bc958806900324724a42955b20e236d4a3f555b8012004c19281bb0486090432080c6a90b2b8c5c98339063a512ca4287a2aab31d1c10083250df603948e891db003e09040dd951eaa4b0d04a925551864a09dc1b889410e7655645b58cf30672540caa85559a3921944aa8888f26ae2d9aa2ac06b28a954e60579538a9e30c7429f94f0aa9753449ec5537911a1c1aa84d5091e4953ce44792f6a927549caa594f329263342a79d5372ab206bc0f581af1b3a0c940b094f3056d5566a93954b18b654dca9394a71739555e7778f6101e63ecaaaac6c921653b8e7778ee301de3c72a96c6b5057152c60d781eb296207b2a79c53f063a0bf49ee91a30c4a53caa58d4b1035e0c94044809302c20adc15e81a305fa0a3c9ee86e50b82468c30385990b2a54b2aa9c2c920d9554629f831d064a1e54440918f27b24cec3828113015e0aec31282fd048d553e83882d0aa9b0b24809554baa6e55260c580e92a8f516c7d64bbf977e2f0c362930aaa33062c07454b1835e0c9401f803d2a313836a588f149bab38346ea80ed1be954de4a09536aa8b41c43955337863a463c3cf9336aa8701a404a800b01c554ee24c8528aa6f54ec1b795372a8632028a9d3d922a603d2aa1d543211554dea9b8bbcaa87072467655418aba0d0497b8135242954fe19f931caa7b0aac18344fb8b7a13eaa9dd537050154e68ac93d8aa6f549c13d8d24aa6b19443975437863a50daa99c0e91f3d54c63d4944aaa4b080413491c901a21944a9293a8aa5f058415b552d804a03043225529a34e05b2a93c35904b954968b49356aa3f0d4ca9454718cba51c20abc15705ad54668d182fd056d54561b087f32a1b223c984453b8a76106c38254b19e0e07747ab547181b6096a994c54726511ece3d98692a53754346784e4f86221c0a5abc7df111e4feca3882cc8c634f549b78c1084bb18c4187825d066a549c1b095190fe918d657d93f316ad18c631895270d4a195c8d883270c6a080472781af253609d417a8241267f47c41344e4f8c6a549c31886a523620c9c37c951b051a465c15c8515267e393a31ad5270c621a948d8825d0c6a06bca8a82bc8c6b549c31886a523620974a8d830f0d4a0c9c14682b923621be419a83610fe61fd48b691a72992519431a86250456393c183834d296118d63528327051a0aec0898634aa2b049c089830f066a0d84a8587f5234e14e46aa550b866a54b2a84cf6d01da3edaa58d3d5169518d619387190a5605ba318d4932961161631a85850c6152c6a93832704ba1c6c3a79524a91f0c3ca195481aa1205c2a38cb1303922b8aa22c28d06960b52a0ac6ab281b049c15e4d7fa7e635fa9b2c325282a0ada617c3352a152f463f9888f0517157c38f425d84ba52041458bd126ca30bc18683270d4a02dca0687f5288a33cc14682bb057254ac0d2879b0f9608641728360a88b1a949b28c2f281a1fd41869494a81b02dc1868327234e1f24a8f952b28192f4612e948105164d945e89515288a52c467954458d4a46c46b3830f28e14d9619386a50e664f7c38a850d0a964d94a228085810a1bbaa22c6a5064e)) (q (ReplayFast.packedGroup 6 0x36741748c2ca1f704ec14c4c2d810e32f487d86890dd2366a5e0c10b05312dee1518fda8f33013c94c42a58f321f6c15242e98cfa0ba45bd8ced010e0ba4975867d21fa2f0465f8c2d1a520a1c0d38313065e4d561ad91a1054d2f0633e9587062e0a1c5e08bff2916461a87ed58726aa43f46165355831655da87ec1a720b52f060d3941d26aa1e62174c2e903262f0404383510402059474c83072596042c813908b19da0b2487e4caf8b821ada5e0c2e9050242d25abd56f06b50ba61748b13868a09dc1b842e983160ba229accaf05510ba629a8bbd1b3a07dc1748ced01d20724a598f9e85d31bcc0438c4118962c4c18b8287067254c41744535aad20dc433e80872ad6552c124862516ae2e3c5e083170a7e1c1c29a888096af171c31280871b762d5c37d83070cee4f3c965810f02161af400d800d002a038ca02945b02c6143404a84b72ae24e5cab6c0c91f792d5e0438d9d19da55b45ab5587810e32f25abc67d1882321c74c82870676461c183908b11024b2c085902705922d5aabdc6a70b4d552e057867d2a963672ab5c08704624aa4020800b001a002407192cb2ad555b60e4908aaad73a646ea8306aad319f404382f7068e0d9ca9086251b3a55a41209537815e14fc18e953727b155a66ff92a90082002c00480e3244554861238243008e4aa2a67c01d001e031aa49c5190889510e1c0837b09690976352854b04b950ae0238045056d4ea605b8bfea613533c3f952cf9ee23cac0768fbc84370c3410d52239ed2488c7d6526b8cc2510a043c08729250fee8ed807100d20fea12ec32704ba1c627bbc2bb00960ae216fc03f03d503262368d60813f004c00480c8810f027c1a28941010e062c5b393090e6e33b416f9309107255b49724087813e0d144a0809f26120c9c0438345031609e41b887411c63367c5b38c119b3603649354ae3803e004406247c382a61e523c1c563068205ea043c087013e0a341a282d4810f021c1b782df0f0602dc6154783a6120c9c16f818b013e0d147b492cf0012048c3e182fd23b609a210fc3270d62152438c4087a6120c9c60887170e0247ac05b93090316087c193808718221c5c04f834506e23ddc7188dff21d6416c078957b15c5021e6cf9309064e1c04608871723d602dc0438f768c6b0584ac1408785be062c9848839043e18d40688c11064e1c5c312809f068a0dc437c8e31087e021c17e827327923e041fb955701fa54843c2463581ea1e0c3c2916d234e18d4710c3412751021e3e180871c420c1a608c2df019630447bb421f83164c243a08d9f05be4c2419386a50e2a152c60893df0c4a20e4ab483192ad61e543cd916d0f96087c1728b670ac650aaac2c5470896147c25e5583aa4e010415b52b7878a4adaac0d1a927e955fe2cb8608aafb0ecc1ff557b83b6422aaa2d5452af317142e082bc8c532d9c3148cecaaef2d9c3148c2aaaeb1944068826caae71234ab8c393103d557e3a690b4aaaf11c46a55547a2c21c82a95c56b05a11e968569047042e3da2165c7a5059545ae9ab83410ac645aaa93c2b705ae070aa7dc06923b553e68e281c2a8eb172c3235309a612524a91dc6ff24754c266ce9309051a55a404f831f28ea0aec0ae9204a613062c9845467891a151c1c984b4a6134c246ce53a18b2a191a984cced2ad218a45b34153911e557c37a833922da223c9d482c701a21e440fb826e829b054c0a68024a5cb0ce4a2542c78676158c9fd82c702f52e4e37e946696f72deca688bc095c72b8c5c952cfa40e03141038268a5830c9c35293a095af151c56b4c11816e02e460840a7814e4b02771cee32aae03b40788f6a9bb719fc8c149cb892a14a20abc34d02ad27264e489cb00491f368af92f68f870b5c96782b68a57516c074836f1f59141e2b1834122da4b9216bc2b70b9e0aea0c1c18310d5097615c85cb292d0966106830682ef01dc07d409f813e0c9c12c82df2612097413f94f9063202dc0fc817705ae0a1429587190c4a087c3e687cb22b24dbc281850706621f0a295c1f9016e0c64295854b22ba032c6ed8506a9f34c24ab8425d84ba4c2604f832704b2320498487372ad20c6405b81f902ee0b5c142828d15f61e4437a8d9ea6130b7c640809f064e096441c87130e2a18942a593091855533e44793faa6130c6405b81f92ad6533c10f428982460a2204fd527013d1f1e19a8360839f073c0e6933c82ef0c643ca87c702d605dc10c42d786320ae415d81a502260b5a4cfc33f2611266e0fc821885af551c0b54177822653e204fc25905be05dc6948c5b17fe1bcc18d941d016e07e43ca879b0f9608640d282bd0a0e0ae4175899f1336057404f82d719a1141e142828d0f220cdc668417799020c7c12c818b16ce0cf4ab4831903f255cca7d828d0a0e33c40bb8b66a9f702dc18c82df0f2a1f1ca9594faaae702dc18c82df05720aec0d295472a55096612c949284bb097462d557185be09745ff42c5861e0cd41624d7fa83a35faab7d18d230d54d62a3844284b3062c12c4afb866e0cfc679425995f655a4640956f16ce1cdc1a481f90d620c7c06b82590f8e1e5418c80b72ad6087c312871684b30cf48b687cf02fa09642a79534aadf320435882df16d62d9c6cf94652adb1e8ca90d1a72a4155ae18c93f31aa955a616f8c2a95f7062c6408afb28ea) (q (ReplayFast.packedGroup 6 0x46429a46298362030c12244fd8cba3202233c03d018d0a7614e8c2a88bb1b14718429d977a18a40c9958b0fa2021cac78cf3197a02dcac99599016e564c18c83630fe61fd43b591a726de05ac28084fd0a06045408b8ced065e0a1c14e819b03f611747ff80d101f203d4aab83c5288e1944233875900b2015c3f1446786ea119a22ec28706c61fcc3b5824d025a05140a087e3288e194433187711f1206047dd8f2901e211727c4c3751f11565e2b6922699e7562cac780b7063233cc1b087f5234e05ac08987f90f0e1fcc4478ced2b32058c0a29596ab3301dc049955701f9565e6cf92f71b1933ce197833519e547d68b6888f1c424d5c06891f4ab2b024c0b155938f0e1fe41b15591811a058aac7c6291a4955de2a59576ab1b1a8c374558b8c5255be9f68192a3eb19441394e318676158c98591f501a207dc1344629977a18a43e88e312b1555ae05b8f689c63062c05b956b0e821cdc718556b84f23da4ab7956b27d155be17e8207240a03140af956eab171f443148323177a478e1a291e2ab1314f421047e18c4a4d6a3e8cc2b0fc21f440c9429d816e0a72abbc63d0d421c42168c34f05a1418e2a587170e2a18dc31e9062853b0a743fa93f48fa3021c65e87d1190146262f485a68fa31f8431495770e6e1f4419e8b668fa3516c0fc91890fa21e8c3288b6716fa153c0be55779b3e07e43f08b6b23121e8ca328b668fc31f8461554498cfa5122ab7c04703d5559e35187108fa307e48c487d08fc3021c65e87e11901559639993e6a31302dc8d3829d0a064dba3f0d565031609fc31493e70e66559c3f04cd18012039a3f0c0b703f20c641aa8e5d1ed20a743f087f506c22e74693956b1ffe3f7c09681431a3e46243648cd0aad7481c0239569807a07aaab3c3311a4946261ad918919a155960438cbd0316320405b831303f2552cab3936f0a060a74ab25567aa96469cab2c7f506c23492aa5c331067e34aaa88c5490d752bee57d8c4b0676321a14ec319234e1f243e0816b04330a7410c46298c5236727c4c0671f124b629b3c60503e522161a58279110a1ea444c93570ca24d9a442c2790682158c710817b01a204b4a8893e88c6319f48be4629985618c407586310c5218c45de88852a95544617e9204910b3494a0e879f111a54441a7873b1f4a5594640827911095596ab38b66aa972ef4318941d0f2a55945b38c811a4a09e41a5948b1b3d18c63188d9ca83f0a4c9024c1986624fd2318c18b2b0e4fb418e853f0de6021c1958165283e1bec1aa8d2519da0cbc1b182870fe61fd48e58791234e45e460c81f7231e18c48c38547060e044c33e84b904cb12442478298814f0994053541f863a367ca0f8d24aa235444ac35285a50a0b640c093e8aa630794377489586761b4c44a92f68ecb045408b8764aa2346b46cd41cb83962ef2a26c3412895072e0c581cb1b391f2e2e281c484b70a5434b91e683971f2c1b7825b03960d0c043951116ce561ca268d9f0e76366c34490b125d6411c0d38c2aa89b522c3ca944caa231f2c1b7836d04b6072c1a182012a221bec39d8087197a366c8e1c317235a1a24443888b0fb645649ec80af1cb6470aa88c25b0f960dbc1b681cb068653a65b394711b3d1f2e3e58d9ca967069c0dfcf6d037e41323e5c25b29d209dc6159587034e50743cd87cb0f2a45b405b831d296553a60e5834306e20bb416a81caa9670864172944b16cd522e8b6888f0a0e0bf4441547184022fb444987a31105096e0c5825b2a9151260d282a684b70dbc074951084af096c1728256a72f052c16c50fd8b8a09123afd5710a3e3ea2174c67d0dd1072e5de8d9d19da0ba404390fd0656072c184875f2b0d1a9e353869724d51d7e14386f3041e093429f875ea53701040b14c2d8b821af20e5c2e9061243f40c981cb190a33c494d8d29066e0d6c3f987cf01b651c412d94491b45072e174808721fa0cac18482810395252e1ad918d2359072e29f820f010e4e5c0e58cd128d20d6c3fa91a722f2532c8c793d90a561c148c38113015e338c312867d2b0a30b412241cba72e14fc379828720da06640e581c91296316ca34835b0fe61fd43c891a722f2463c9ec8705022a045c05886170eb54e5e04393971921513e8c7905b284f0a8c8c350fd85d20dac1b690b49aff2fb43d192e485d32ef41748d9c8a570c5429c811902dd0ba604394270a560ba46488cd1062e14fc1b187f5234e45e4a7494cb231e4f6499a91870e0a080408980af19c619f487e42e9a84e064c29582e9289e522c1414c1998323454ac08d7ea9171d340b2835104021bec1838285041e1bcc126853f063a561c3afcd25065e52543f987f50f22469c8bc956127b2461c38280b10d1e1d7a87ec62521f9472e29f81192395513ea13852b29160c74692944f2929522e18e8bed0fea52546924bed863a14fc8d3917917d9509e6ce942719d9220e1a08882a84f0ba41b7852b031655dc8ae916d25ca2d9a8dfc339284d457618e853f0f2a22045f6d3d9237e1c12295c52b17da4a6c140906c97db14ac14086f3010e522c6488c4b19a20c5c29f946906be45743f987f517da469c8bc918f27b2461c38294a7854202bc312879103ee091aa45d06d039232029cbc087294e3102295c18b0a560ba294cd4030f2943f6ac28249185b0e7c1ce81c485d3) (ReplayFast.packedGroup 6 0xb6416a814702be068c14a80e523b607cc00f91b70b7e49aa660c32104f60dc2658cbbd053a09ecaa44337866e4bc2643c79b0f0e40da633c6770d6d316e13285289663030c12049a18692252e39d837081ff03fc6cf48438cf2125414c47858652190ca9091b08e3b5484389470d84ee0d14190947081ff2ef438e80ff0325125e13a834b2a49110613a834b23910f2619a9546845b125c33d40f39e4a3db407990c683df02e4655418786a20b52083c0930c0d03fe4a5829d04ea1c7407f83292abd03fe14e894b04ea041c8db81870e3a1d3c07f864304ea342a07fc29d1296080413a835104d2021c14e894b04ea1c740c3874f0402041c12081b101fd041e0b2894b06a20a7410081070df20c1c8dc81870e3a09d4043874f27ae316c31c877b03de09a40b283510df20c1c8f884830192319c024804520a63fc48888715227a129c2a48cb083df0d4413a83c9239200f4332810b8bce07ba083c71d030e1d2c4a5835102ca0a7413a82011a2a110408382692092021c13a89a102ca0d443a58d15040208b430880c30c7651dc64185a72392179c0f64107853a252c13a8351040209a414e81b1010e252c13a871d030e1d2c07fc16506a234544d0820128ee472407f8c870216041c4a5829d04ea1c743a5870d03ce058a386c1f301261214aab90ea88830d4413a91c9238a0f240d880c324fa41221e4c35104ea47243e9820127d2038406f8785004a03fc643418792960d440b2829d04ea080422086f9060e46e438691b7048206c43c28269010e05941a882010df20c1c011863f0c72190c8dc827501be51dc20784830192320c087810b0b4e17ec8e493c9030e1f8c89f909b206644d4892928b10860f24888478586a209d410093e9052633048e4470d86a2080413a8269166205941a882010df20c1c1428275010e03448e491c7053200348f893d70c8646c4824867d0dca06940f98cbd00ee02bc049955701ee1e143ec8315054d061e386818699630a8c6584b3182ca0d4437c91b904020c1c13a93e9052647245988cc18fa651da220c29d12961c7413a80871342110414e894b040209d41a882690e9a0a744a5820104ea09048db8d0b040205941a8819f036251dc641874d036618ec66085a688831c7422049a192ce26845068315066a2fb4961444192960d440b2829d04ea1d3468a8441134228345f694be9a2b39cc8dc44418e9a252c14e82750882342e24180c9218d08b61a8816523e2120c064800d03623b1c11690488883252c1a8829d04ea0804220826899e7042c08381628883252c14e820104ea030c3a6835102ca51dc07f91c9190e0c04085810f020e33cc2168441030f061c2944cf392960d4414e8275239203843a6904919821d3467987710dda18140f384852aae3d3c7f8909b227e449490d903299e715b40b184d701264b42660c5fb0dd9321e1a8816524760c1c3328e590bd6060476e8ebd0fce38aa641c6fd052e0c1a608c33516973eec3904b31836255a2441c29305a9008e2d1802305311f5e00d800d018d1c764a5829d0316321c19091e3068a021c6418747197a09d410083150fae1c743ee87951ac61174a6547dda2da223c441471d862a2cc45b48b4b06761b149ea8795111e1c7432891c88faf09d432191b1236e412433e80af034a304418a8b3116d20cec14386c5054e1f5c3ee888f22b25202643c275068a0c843e894e91b39320e4428b6698cf4b2c134800d23e1316e824871318da06cc33b9510978733c499a8ce29297252c6cf4b6b86161f1a4a5cc8112962dac980894b16cd2e761878360970b0c546aa4afb8682540c440494b8316252c5c28b9d1a2a2f0a4a5cafb03161d3c0c5829d010e252c19493d7190631046438c5b18ce326618a94310f8d320e14e894b06524f5c0c580872a96320c6608d2b1ace0c54a194c8383160a744a5954b06524f5c0438c831932523c6554c83aa960c54a8a83152a960ca49eb8d0a92972bec0c58087129631046438c8318b6321418794f52359252e043954b19e633046d08d2b1b460c3c4a54cf399e63456aa5958a99e7021c64c8d271a5246b48d488811a2a223ca9f8d1f18df12349094afb83160a740438cf315f636046208c871896316c187835f0fe61fd444791a722f24bdca64852b18ee31bc2a38631190a543635191b08c63463c8c381130c6136066798afb03160a74043950d198234ac187835b0fea469c9ea8d671b02368c3a6830f15f60d6c3fa91a7231e45e4aaf91870cfa0a8c37781e520b554366798afb2a1a562e1879514a6ab0a1c9aa550d83163492685cd0b2a1a4f528d4c52b23824cd26c0c30f0652190c5cc8d8106c246a42954cf3990233cc0c5829d2b1634940438cbd2a960c2c1b087f5234e4f542958d7d049646c46b0550daa1a1e52ac5c29d0316552c6798329010e4f5c3f18d25197a0c2c1b087f5234e35562958d549f770c748b04e31836202340fa4cf399e638c2758c31506c138c60c5955e99e7062c043874d1c62368c6438cc11a560c5c3b087f5234e45e48c7918702260a8c0a18cf29c63062c3a6808702863ac46428c4118b60c5419a8e3106c13ac60438cbd0286062c3a68d9d1a4a0c543b08e318fea469c8bc918f230e044c1518cf3a0b6078c0b147e38a923ac2231c40508da118a27ec4fd1b3d1f463a083708a6b))))) (q (q (q (ReplayFast.packedGroup 6 0x39ce1928049009a518272cc1bb0b824c12695d06d1e2e077c8554d139a56348c2768d129c9f051426b4e2ba37252241834de9a71a2af42788aa69b77165c2c586b49acf067c0d18d669b4701bc03481629b4319f46c0c311234a393a6bfc1af03d5359e2d285932a5935969ed83112349358e2ba889702f9340e6b18d1909d6340a6b1c4f109da33fa6aac479174534ae27384e11a3134a616b94c29a4f0c341888a609a3f17ec0f94d15a47a46fa00ac015001204aa34bc6972af5342e19a9161263933c62a495668fc314543f08dba99df15247d08714854b0464152852a8a6b1a3429a4cd1828e0b6265fc5bf23991f9e1889174838f172c0e34023804632fc0c943bd80de0ef40ad4413807a47c20dfc00b19a1008e01181bf0fce0d242094ce3801600240724cdf8a1a1cb2011ccbf0046064a65fd3e70fcd32c67ed8fe503ba3f620e5c299060d008e0df818b04ee03a40df802303b2072c0198cb08e2718fc35087129963516c241956c820f07b408381ea82e70c5429c81729957152425a4c998b8e1af2648c13d283d321e35592b4912b04d444a47e79b3e021c3f38cbc98b70cd4a4747e798b606fc3f38033190d1f9e3f38c5b010e34946ce8c87066a0c2c1b0853f23521fd46be91a722f2463c9ec87050e0607bc08980af0c4a19f4ac2839f073a071482d4c879a4a32646b04c85862a117262dc1bf190e00cc6b0831527aa1e548b68c8504020d1413b87dd18b53216640833f1909321e3f381ca990b519462dc18b16cd312e0ee8f4898830cfca3241bf810e06fc65e4bff8696522a0dfcbff0fce0d641418087004630ac0d380b7037d2ffeac387e7010e008c5ff87e71856008c04381a703960c8c620905a97ff0a0c5ff93a929653106975934d0e252f0e19183430fa12ec6143853496470c8c3f14a0584a641e23f3c1d900450aa618582a88e3b08e413f47079e3e0f3478d435f83f20c4c3e0429d862e1c1a14ac7a30fb20aa207fc7a30f820a1416a40c9861e4652019c32927ad008e5de829503262c8c019829d01fe0a541af808727da1bec100835302ca008c38e87e704ea1d4419483071762281424180c921512ec61a982752391281619491b10c2219dc935471d8e6636721afcb23052a1c043a8829d01fe0a540198087197a282413a9447250a1c746929401235219841888a0519da35f4a3d832f0d4e0d7c8f382ed19212cc60d88b3096470a545918192970b4874a254a0d86521a5438a4a0ba2de52523f3d1b90652282a011ca0d00461f3e19483068e3b09d40d9860103d900ce0198bbc84ab48d411dc51f039900ce14a8033032507bea13918e8067561c14a829d00660ca418480ff04761c74692946906c21fcc3fa91a722f241b472e9447216607bc3e78c8483df41b414e8329061203fc0f7918f230e044c08a867d170a3ffc80987e7059209548534b858302057c911471d80660a5414e832904760c241178d2528d20d843fa91a722f2367407f944706124f648c791870226045433e82a32072416438e8fff1f2a057c0768f008e3b0a74194830903023fe43f382c920a20956a658bc3282e4b4211dc2eb05da50620f7c0af047607ac03b815f299a454a0e6c54708961c742244033852a064c5d8830f006603fc14e8087189607340f78c40839b0c3c0e6946d2991073662d856f061e0cc49f3873306c21fcc3fa87df234e4f545c28d6327da337c14381cd04aa42ca62dcc8106620c3c1b087f51922469c9ea8d649897561c07f8bb1061e00cc14e808727da51a46438cab189652543fa8c91234e32142958c5a9957321c5d893ed28d203fc1878033053a021c1b087f5234e14ac6558c5b8ade059437d854b233e46c433e8355237232c483a92bb012607ac0d2935519c6316c7d04cb183da33b40d2935498b7102462d94ea99570c3ca348cab06c132463798c9099571fcc72e906d19221f3e67882870f22093c3e74c918fea45e48d387f327b2463c8c394a71bd1321e01990b496d3172c3224535862a14d23e7d06d1f5a42cc0c0954c80670a5401981928a6b14d429547b581820922071c01d002e038a019c087006632f20f7c1ef1956321c9ea403397624fb4019951a859f02a420742558d92489c6ad41cd825a0514a5482ce80672ec49f69469062a0d843fa91a70a5635f45d88315053a03fc5b493ed28d20d843fa87d9234e1fcc04381650ade1bec2a5919f236219f43218355237232447ff80d10f6a0c1ca7581f704463e8483a87cf28d20c546408ced1406281c12a828726aa07343c882a90a06045408b803302e11ed696585b1803600540734033841e02bc05882490ec607dc3da8791006616c47644c9182ca46e40a0813b25960c1c91882030446475c5e5808d073e01425d8c2951a492da614a8193010e32f46ce829d052a4fb418a86f316461d445b493d9231e02bc692946906c21fcc3fa91791bd2461c312867d05421e440fb8249171f07943754b69a34e1fd4a718d2496474f9c07f471d8726121214ac0ff053a021c1908cb1040209dc14a873727ae2c8c5c78bb1062a14f405c93d50f36206c21086250e392c8e1a48cc0852b0a7407f8cb103162ef414a832104ee021c5b48cbf164635fc6484b69852a0d2419082771342367410086fb238645748b68b6925ca33ba14ac34904ee080419093e90882) (ReplayFast.packedGroup 6 0x4da673383c500024da43074dc9879e0f2c6e4536988b6212400093690f3256da9b4c5130a424fc2733d36908b621246e683cf1d69116e42483c508b6399c8c492699122197a733c45b24d20f2c73352699092398a22dc84908b64da475a92691cc5116e1e6845aa6d32124ada445b88b63a14934d26900d20f14000830505f617144258273090a49ce0c8828088b749a403492731cd2179c736845b1bf949ce93480190dfe1bf40cf95ad0b4e17141e38ea2a4d3000402091ff878a02527c4c1991f1146268c483d3078e3aca8c4ce9d07963a82424c3c5000221247ed8dbc9c030f6c7344891800214942898e3d25ae1122424c3e10beb0f6c74245adab7a39822c4c7650b110f6e0cf85c503a50f5601783d487a32174424862c87631b8c75442258f3e05b20e9c6ff0dfa0df48c44105808e08c48ff40018b5a56c40ec8dbd1c960ec473b95ad03a639ec2f481f32b5a17ac74685e91d0a01cc027837b033e089442888570cda0b6c5648e0107c2113470a8105004a02840004225ab5a17a474283e10449074e0e985f51d09074e1d88e772b5a174cad88dbd1c9616b40ec85ef03a607ca112d3a7243d074e1e886ff0df2074c9d394751d11074e1e880590df6214442b866d05b6074c126866b1d1a116c700806f044a00060008de087630f6c73d85f51d0a56c46de81d9076117d60f28e5e87b71bfc37e819f06fa0f6c74285c523110f6e72595b11b7a3a542f181d907b617d4448521fab7a3a222d6c5ad1d2917d602c885705b649ca2d6d5b11b7a392c02c8e231cbe079474281d9243e1ef433682db10a217d41f085ad1d224da49348e148beb397c0f28e8503b256c46de82331d120f842d58e4b1c46487c33688510bb617d21c6c41d071956f637f86f928e956ee37d93c6a8eb08cca3a527387b649caadcc5ab0be556deadb8dc1079e3a72adbc3c707b23712adac3cd1cf556ce73d80671c9556c60f18e5eab5f17ac73655ad8dfe1bf40cf837b0ba2169aad5c5b30942105c1c455a9a57e11f496247b98f72243aad3c5cd2a355696566862b1565568e2e281e50466070293cc5db24f1568619985571c3d547e37d951eab3f155c2988d62ab3b0c845f65345864e15149a2559b8fea56668d391792b2721b48c343918b7a0e420d6c0370b7606b2ac7c325232253ac334558bab160f3c1ef9124ab173d3c1e58f46aacf559c89283d32209559e1d683cb2acd561e2048448a2773f5422d913aaaf70634074547383ca0c4a96bc23124e90c4e1189472853f0c4c14f845125ad55b62b88482aad30fd443f5567a2220f1c8925563807606b2aafd0b10942429282bd0570942413aaabc113066a0c44a625271a4e2453a9b1c3350ab64d8c9a6554da34e5212798c4eb1a2d3c9e79384a11e61552e2a084b4aa933c641e38f1aaa8f1214875553f8a3e144425a553b8aca4c3aa96c5170b0144de89b84a122115486a908aa908ea2acaa90c47b08f234ea9d7d465275d4fae2aa93eaa0df151c25a4391a0de0e42784c3211e115476a94883ca45b150c9168580aa3715048be5511851a4ad2a81c6a528b12c8e3a08b22a9d317a41dd54e78bf20fdaa71c30b1a154ace31b92b2a9af18f43568718a99b0d0498e54cb81ba2082a64c31502dd531e3fe8362a98714f4ab15463824e54721d8c05b07611c4e1948712a8870ce4a31542d823e539a7cbc209285908b614b822c8ebb14c43ae4c83861e5282094c16719050426355944302523e5c08484ba98a70cd4198832f18a552ee18d8702a9670c640b854a98296136aa53c1270d5652eca0a4d798aaa155c5744b2b96564bdc5a24d439af235242708d429af313942758d78a94349c40b84779823a1de2a45c5550aae15445b254898b9a0eaaa40c5550aae2902a38c0d729ad51a641e8574a8cb004c00480c4a42b2d546bd855706824852796cf2d0ae9412621f9048977707840ed909897572eac2758bbaa8c30c3c70f545d8a3e144425c545b863205baa2cc3270e314fae9f58574a673155499c54338aaa0cd470f538d833e4e32a18c3250486531c1235427866a2b72a0fd54115a9506617e826a8243003414781212a4d486e248921aa80312440ad5175852245d2434c53310d14f7695f8231088d2d6e0618b5b088d4f5e19281b90cae366415b53a9861e05c29c6c1a104854d3618887c6a34b4afc2234779892a469209bc779026d3b260a592b09aab3b246aa8a42a60b17042e282b8a47b48f455553018b860ea2691c6c50da6348a978d16f27e94bae68880b915454b7619a8d809ce7209c3814b5b809e39ca5aacb5b09ce13b45aa4b5b96b613845b14d99864a4f726bdcd9909ce13b46bd4d999b3213846c452c3864e4df438c529f8a96110a945c28f06020a44a9d5287861e4e4a942c19f03e149f60cf81ea80f3155c03c523d88ea2ad2911c1b500a1336e27284e719b54876146834f05a5486e1479286a387172c96e51a5851e4a7a8c7c6b3057145d634f91e6a2bb49d425b82b50969454e15e82bb064a070a89ec32528b9426e24984d8a103469c0b85055808a5282828c5c9074541262e49458a06f048c0284fdb80da010404a4f2d912e05ea78fc33322e1308e0208c229e173c7c79681dd03c23c2a796cf0103be40e278fd0552102076c7964edd8302058a764c47b08ea2912763c5cd0d69)) (q (ReplayFast.packedGroup 6 0xbec08484691d663b2c3268e6885f70bec7428e771d1a042420b85ab06fa11a475986ff0dfa067c2f585a70b9e10645d28e548833176c0cf86fd0dfe0df42f585a70b9e116c20c86cf10a617dc2f8441988b60e242508b6887a310045d142fb85f636f21d8c15f02210bee20c85d50b5601b4084861508d23acc22d82fb0b16173c2fa86c11d520ec49e2885310aa1f9422a8e05020a39346f2819908361dc426084f709f20f4423988b68d83116c17d85cf0832175436088530bee1e32360c45b02121b0420b85ab08d23acc42e86cf24aa21f410780cb1be11b0636095aa8beb144c2908e611cde105c2fa42fb88320104084865108d23acc00082fb0df6070c40482311cc2472420b8d6d0cba31a2404ce77008200040e1820f0baa16ac084845b082e4954430885d1012214c43e878d0dc237ca20cc0410212185422d80011d4616d420b8e69175a070c408820f083237aa5d6c5cf1d9e0424751841708d23acc5d2c5130a4217d625a84a11aad04264f881090be927c60178e7a9233077c02c92788bef1b8c74841099d0217dc0848dbd12321b3c4f88b69800239dc74887ff259238524f8ce81021217dc6de89190d9e48e473b491988b6244e42993a71c9521269d38e468bef00bc2fb8e7a8d831b3c3718853278917de0008848821300bc0848eb72b7a398a084c3db02121bfc37d93c7243e17dc0008e4703be1b04424c3eb1fb517de73088490b5e116c73685d50bee1b84738484988b6000442986cf1cd637fc6ee80351d26104448b402f805e246220cd1ef07190c4e37f85e70df61992017c6ff0df6244c9cd89131cee212420b8419005e3acc00086fb122e3b2c6f68313238a2042189c31313e121260178eb3075a116c42449f1860a0bec37d82690cd524762298dfc862737747238047062600bc1d6800103be36e403493bc922711440178e771d66244c7668e6d0b8a245c76885b508b600044088def071a200480a845b1ca6019c2f08ed6922739dc228802f1d66245c7688417075a116c2f7884987ee34ea409c4191bb9193637f86f90b9608cc3264313805e0c4c75986ff0df2204c75285cb0c9a08cc730481388b600045d38849062600bc22d8001033e171448988131d55244e75086ff0dfa244c2d385e713e1204e2e280010dfe1bf40cf891d000200bc18985c51d423acc1d68813083637944088e6093e31144753491d923a36bc5e248138a361bec29084d5175d0c4e0178eb300020c4c4098919805e3a02409c41717650c4e0178eb30dfe1be41898b691d810c4e4098113005e0eb422d80010dfe1bf40cf952f13e2173c37b84a3174a246418949f19026044ca97802f1d660eb422d8001175a2ed42538ba507ee245c4f84bad800210645d684a71d212ebe5db86c3175d34fe1b787489027000428985211c2a4b2425a8812976b00047698dff1be1204e4098e15005e00049648ec309422ee21c6c0350719245e37f86f916d1204e48b881293e317140008ded102239aa48bc419082e37840008dff1d11212601783ad07ed204e0178eb300022eb4000802f1d66245c22d8ba3075a1bfc37e851b0a42067c1fb85c50b4e17e45da84d509c62eba2ecc001082e10642c1ce191bfe3762189d4e70b4d00be0008583005e176418992c90dee1b6c73b90051c29203e2508e90805f00bc7424583805e160c74246f78b9e1bda2c1c583101e37040ef8e4c901f176401783ad0b060ff472f8dbd2b7a3a2440793cd1d21203e22d80010a4a144c2e792c9102254bc70a844b1bc2128c20e8d388b07000418992c91cee3854000845b005e0c4c96485cf0dee160c2ec86db0b5e3e643ff45838db63a8c70b84a302be389c26380650b064762189c02f1d0a3a4401785210dc6144c25a86eb062500162628005085d0c4e28d83ad0a42135474a8e77098a0c4a360cd3f1b9d042676595bd1cd1014e1b7874c805f21242e2802f00a6042437b85210a2612d428d83ad09aa39847338e6e862712846bb41098a360eb429084d50b8a000437f86fd0a26067c2fc85a723aa007c00887cb0212398426289df0946128470892c91cdd014e738802f80a617141ba80010a261be429095bd062641c430485d3005e1bdc25a880f0c2a204c3608eab1db6395c25092390332360c6c28ddb1001204e2da85b31d511b0630a851b075a148426a85d30df60dd426292491b26365c4f888130d8220c2407c5210a2612d428d83ad09aa3b4c7528e6721e91bde00086fd0df24b24a9786b4805f116c0008ea71da23b5c01785b52492203c36790850dee3b549648e1a86270c4cade88490b8a000437f86fd033e17e42d38011038608c41d6851b0a42274c26a89f5098a3aac87a841d1be5212672f83130901014e0008053109234feade8db8909334fc4248dce9a7f0004029c04107ea0254029800108b6183c36d8481090a0c4c2b885731ce121261d6851b0a2614846e085b51092374469f84b509aa374c733c4a10dbe13146bb4d3f9ba637446e085c5075a116c37f86fd0a36144c290819f096a135425084c51a7e277c6d7c5f90b4d21266e085c508b6000437e86f9259236bca9786b50db6374c26291d88627000429285132b7a0c4c225445b88b621241e28e67257e56da759c0010a4a144c2228dff0885399e9b48e670002012c09387ca9b9337246e283df1d65) (q (ReplayFast.packedGroup 6 0x20141e5844d07b621f41bd83c507a221fc85c4805889a0df41bd90ce889b0f142cc859106fa0f1c1eb83d307b6202440243db87b6113243fc5990b2221fa448c37b07024a4243ec37d06f621f488083dd21fd21f61e683cb220d21862b2858090bb006400f924a90ab0f3c1f083d92201214e2b5852890970f1c1e68f38902b1a8c40a439180760e4240ac37b070232aa22dc56b08b50f461e283d1090a0dec1be95b707a220541e383cf1b7e15f2424c3d71e8520561e8837b06fa56dc40a8dc30af920561e8837b06fa56dc9cf857d86fe0e042be48138aae0ce4796478d8a864dfa37bc3d5093e0f6e1ed837d06f61e3437b8e9b0afe0f1c75d478d87b60df41bd91890afe0f1c75e46f786fa0dfc1bd83810cde559c2bec57b0aee14a21edc37d06fe0dec1c083db08d2559c2be857923123a6c294449f86f60df424f86f70f1a0f5440483d307a20f7488081e9216d20261e8837d06f643fc1eb911d03d242ea3c6c3d507a20dec1e583c7079a441c0f490b887a30f441be837b0f191bde1ea86f7002200648ff48058c16447237bc49f07aa0df41bd86f70f1b1df479a83cb1e6d1df61e983c71e811bde24f83d507a30f641e844a7894e5212360c32104f626822ecc6f72ac1160e0cd819d0f81127e1ea844d878a12121f1c49f0fd50f562c183e313ce11341ea877c88b70df41c084d487ab0f5429f83650d8217642c1837b107a469c8bc845b290a4f648c38e09022602bc33e86252b0a279a360c5830d8220f48d3917927b2107470446c187aa14fc1b245d987aa14fc2ec85750a9e1b022ecc58306f620f422d85d88d830df41c085750aa213544e3458387aa0f6c29f837b0d82160c41e83650ef91bde05c92ee8d83279c1ea853f0d82154c2ba883d234e45e4a4284a5230d1b061ea83db0ef917662c189c487b717642bf857b07b517661bd91111d423a7c33743d587aa26e220cc0930c110f5623485d90dee10642a186c123520f544f046f78dee274a3bec59f0b3216442d1947a8def11b446446c19182021c4b3466f8af215f48cf45d988d217642d683d50c9b27d42fbc4e113cd17d64ef84e713d51766234837b06fa0fe42d684190a1a057c9c345b9863a469c8bc853b27b116b6239846b1171160e8d391792872521227bc56d1c9d129e8e08e0888b7469c8bc9485094e461a226c37b07021504226933b096d11361bd83812a9510661bf837b26fe1114203c62507e302bca7843e38942128ca5143db86f63ab47578577233d0f561bf837b0702151c25a9535088a19f4312953687a30df41bd83df079e43fa1c6c3f50c1d09be30c861d04dd01f6076807c87131234a99930e82131ac4a88409f84ee5672032c4b7264212e201ac3f30b86212a000c001006a3a02000c38900021b6c084402f810e2922000c02f08b6000404f8e8507b60fbc73d8e952b664afc24d842e8003000401795ad0ba6013c22d83f11fb6025495f8e7b00d6126c0328e22813f00040178799013e116c6de838d1cf60f8c72592bf03be1aac5d4438d8002027c9648e151b7a3a5492488150efa113472543898afe3a6217dc6f90df61d1a04fc02f05f656a495f83ef0df21bec375809e85f70004017879905e60c0495a40bf863a36b201ace5f243e00d405f8db9006a0e247318001005e49d4312830505e600d4123891d000200bc3cc804f06f60c04290819f05f50e26000802f07ce3f6a17dc0690142476c58694b720aa0442084c6f90df6027a05fc07708d200bcad680bf006a380417d83ff02110bee2f38e6d08a2398a01ac02f08d249a405f95ad0a36144c37c86fb1d0a0f6c2f385f9006a34fc2c040bf88d2000401787990a36144c37c86fb0bde02fc2c08e5f11220dbc962807b0e91042601792691cbd02fe0178001017e4b5c72f410588e6292a05fc02f0a26149423485ef0c4a00043cc86f90df61124962807b013f1d1c74c40358df61be43a38ed908a23af2017c09f1cc2042401a845b005e27c41ed809f1cd20f5436788531091027e4f883db1d0a00d4017810908d23acc22d80010dfe1bec2d5809f1c9a077c9d3891910a2093433680bf0836379440881050b163814564866f1d4d02fe4f883db005e01dc08484691d66116c00083d0813f042401a802f08b60f543678912806b3a2401a810908d23acc0008dff0c9a204c2d64035805e01dc4f883db021211a420089f107b600bc08484691d66116c0008ba31cbe193476581df1ca100be017803507b6398c01a802f07b6371496f820f1d3a171408484691d66116c000819f0c9a204475b8de70b6a105c1c6880510be1bfc37e92551d72179c4e985a6806b0424234802f00020bec6e28eb50082027c6f393bd005e0e2475b804100d200d4703409f8832010408484691d660004118809f277900d6084802f1d3a105c00086fb006a21f40778099100a101c05f8455041e53e475c4419805e398a1c4c02f021211a4759864d1cc50bee08484691d660bec20c83891b9e19346dc4389871213dc37f95bb1da113de1be810908d23acc37f86fd033e172c32695af0b4d0e2608484691d660e24752864d1cc10e262ea810908b600042d784f70be2214c367887d0ffe0e245da92c90b050e2622d85d5021216bc27b85f110a61b3c2dc84a1071205842ec44f7821211a475986db0dee1b8c48b8ed28833) (ReplayFast.packedGroup 6 0x392a029c0531b911e3637c86fb00a63a0237bc1910e8d193673b83d91b79167e3728cae8b0f000471a8e91054638522b9c5bf0c8d13de6a98ca72352351224fc6f90df6014e2bf805288b7016c1e7857288af223c4cf44198002077c0f08e2e87a331e432e8d9686cb11cc1b2438186660c3c29994a086fb004412382430142161a1bdc3492a55006617e82ef056d004600c8a0907a2116c24f837d0702004447f84e709da23cc477856b09ae24640ae88908023006450483d108b610642cf855710e614cc37b80110226453c8d3883d0aea11a44f74011803228241e8845b00220dec44884568833006450483d110e60df41c0856b09ae04b48a6916d0fe60d8c43943d18032282424f887306fa193420c84f707a226f447384ed0f1a26cc3ca88b906f6044c8a748b98832049c1e88891117120564cf91691f4513de27b84190c9a006450484e509ce26f227bc0191412106432689b509e227e220cc019141214cc4398019141213dc24f8a0b083211a42ba88450ffa21f220cc4190c9b19343f9887310fa13da326c019141221cc37b837d09ee223c99c916d102a453409684db0c9a13244ff4815902a127c4398019141245b446048158032282424f86f7120a193640a864c91af11643f544f791ae21cc24f890b066600645048a0b1351127e51089170ae2127c0b28873061e1bdc4f584f70df21524448919f022615b48a791590ff61f1c50044f789ee27fa4f5c6f709ce286443989170ae2127c37b89eb066a0c3c4488a05822649c24f5ca29102a28924d4c87312a30c3c299892b88e6387a48bc18d141213dc32648f9851a141a468c74f0065127e5048011093e033c48b845b0a921d423c6d16d0f1a4532464c5670e5123061be84db025a453447c487d861e1f1a439c011135115f61a192b08023062c24f80110c9225440c88a0911f221f42998557067a05f48b6883b0af921761a489ea8afb064450488f90aae15f42ba48059f6e28148654649868a09dc8e445f58aaa13ea2d6ce0d03b6078485145a386de07d22c8cac9208d0dee2c885a306f623422cfc5f509da13844fc4011802211a40c88a09031623221bfc5330ae903363ee8872803f0d24395401186fe23041bd837d07ee167c2c886490b5a0f141be837b07f24b7c82984190db600444028b69223e442437285bd226e001487a40118b5a10641bd837d07f24b7c829859f0b2219243a0801106f6007c89c80cd10ba24ac7be4b698b3e16443248b68974702e47b54b69900a44e2586d13b224916b60c885ad14111da619f865d01b61da2571c0011c6e1284720492b842e24aa564d06d03ba42aa510c019141124d68af934c900b201450c48c9919223e449a80d910d127c639b80328fa7420441e4599864e4d0a24fc59f0b32199400c87d3093e28623e9c7d313e200645104a49a6e2501a510c1930906152c48b47d38dee286400c8a0914421f4c39b8033126a4dd44644a218032120c4f84a0b8aaa155c48549f580020c141798277048527c600c8a090fa6116c4f7c419118127ae191873706e110661be837b0831279e8d5817c93c309dc1ed437f8b3e16441bf837b15c61114223854b0c8d106620c83f890fb21f446444198b3216441be837b08320fda4efc30b141646fa4edc31f06e117de29989da88b7116c37b89f5143220542fb49dd861614bcad049db861e56824e9c32f1c89271e40d883e938b11ac2ba491782ca245a4e0c3551f4926e606d8868935f1e8c4c4d1a726ed259e06d8462923b151c25e49198dee241248bc6fb28f913de1be838109ed236e14688da922746349c948eb863e4cc246dc6a5064e0aea468c4bb0d6e22461bd83810a9212da42ed111083a3df2403c4630ed61e523c6c12d09b519be06b833d100d15f623988c8869f0d3c4a044fb88f215d222bc9af09f627bc27089ff08b628a419a85550dea0df4a5489890a5a0dec18794950fe61fd444791a70e42453c24e84a30fd6115c86744fb86f613ec510857b8d56508227dc37d06f6139c4ff8127071205140a5812d120a26241878a0b22990f560f381c48033232427d857b11820fd41ea84fb118211f42bf80190cde15f48e88dd48afb1be42be466f8df200448f4857c89f70dfc1ea854506f613ec222801f00221e3432180c489f716641ea86f90af616441be837b09f61cfc303860907f207a472d866e89f70f444dc837d06f60fe427d8161112113ee1ea857b0a8a16042b2859f0b22234432483290e2a00441be837b07f221742cc815f02c2024c3049345255201842cc85910af6182436d83d50a8a16042b2857113ea0f441be837b099a13ec46d84c9203d236e033857289f73fa427d90d8899b41f484484cd200123461be837b07f20f542a2858110ba15c41e885910b464d3c636871106520c9c04982830d761b6c86690791f6e42fc02f8572914b15142b387350b01202613b91dc87ab0f441ea8a188af70dec1be88c107ee15ec2bf83fd08fa0f442cf8591003e119c46886f90afa059417893ab1cb631b432493d113ba083c04988a511b64e8c0b2837b0172202470193b91bf123461bd837d11820fdc23e83fd003e119c37b89db11a202e42bf8df51bee15f2460c3d1137122e637b89c090ff1af4377487d91f2035c4a8480981b223aa402c9d30c5624d2226c56509ad0f6e1a2909287a3)))) (q (q (ReplayFast.packedGroup 6 0x3c00e80c50066533a48fc91f131e2886199830b22e5263e0c8818d0e7e22c40078017003a039406c8a210066031c4c780b91ec52886458800f003a031449280b71ec5258682f8fd692bb068c16a4957a896234a48fc73f123e25840c8818d12b2237c4558333215e22ac9f9950f12b9247e39f800f03461f8c51082eb06120ca4089891f031a057446f88ab047a0b4c05b896312ae34540b54a258d4645f24aec91f00662572510c73f0a8a33c435184bb0dde12e49cc952c94333a648dc4a0d8ad6489a505c74f18d9282678f8362940302343e9c1b103d51df635892a08c3317a493242af88de2aa2155d5a514b900be72d802e82ff147429184d4805f397c1a282012322465c01780af02fe0aac8b28d99037609ac328878d055e46c430c818b0a661df42aa8add0aea0b743e9477d8a66280441e877d013e33ea500c57506ca52023bec83b107a45b404f8b7725ca2b5230cc18b08e628ec567870d15990abe100802f068a0aac8b28047267d0aae1a2831f06e20aac01782011cbe09a432480a1047e0af42e38709040218649d88da3118105fe0c88087158d00be72f834504020c7c5c991b9254609042e5817f055e00ba3bbc6430e8d0abe2e583450c9218642f3877682ff1af4324402f868a397c8c8831f0402090415686eb005e057c26d8345063e080412081b91cbe46448cb8269237253543d780d1050a0abc51d8a8f159605fc56142af8322021c2398345040209a4068802f00ee06440438553055d1bde07d87890ae90abe07d8787107e0dfa017ce5f068a0c7c8dc8201048206e4a6a82690f5e464415692a30b962e4c1b886490d7a1e3415786f707fe4a8c1a2831f06e2192430c8d2b040209040dc85cb234619141d387430efa00bc5218ae51aaa54947b880b9176d0abe2bf8483293e1212155c2011cbe0c7c1a282ab296a27fa155ce5f068a080418f82af22ca0aac4ffce5b060d0abe1a28201055e19045df477d90aa1df41edc84b1e690abe1a28e5f1cb646441578201063e011413583710c321ddc3c685e707b647c437bc6430dd61bda4fcc0130012031a4ebc57b0cbe50524dec28d240926de19893fe900f201c9ea420984124aca07bc40508da1e1c40d876d01ee107c22f807707064ed248cd44d117f225c1b2414f892a053c26c47e7a63a457c43e46658aae51c21aec31106b91456312821e8a230c3ca854443a34e45e4318431382265532178c39319b108f62a285650b0233c4351951b26064c3c0268e8a8457469c8bc948523361c0a0ead4cb1f4500b601681db00b24ecc0ea4227845608f41834035844e00d42f381e9003a067c0d1800f0b261684ab48511136e0c4c332844305e253dc1b58283065223d44628561088e036428a89d70fce263a28ac46d1fa63f2420e8f6485e30bc491880c4888706840d1801d060e14542938e870886119c6f189ce8ccf008c45f4227806a179c0f485bf2ad2089c4de451184c20a041a48666844f07a42f386191f024e742f386190cca179c2df95690c32191401a85730472404411b822721f207a47c089190df61cec392830723720a042898263052e19e44fc8511015a27aa4fcc6fb0a52102c4f5c08f011600924dec6190bce199491f835306263e042df89eb137a27bc34a872d101e14748dc49ef99be1c524f5c6450c8e08e4396850d292526f611b8323050526de0f4806904c648fc13e8281064247e24dac2bd24ea56124d9d46d26dd1c4e1948a0d0e2631b431c851293530c94385859e9233179c58d491780e2244235ec6190bd6144a03ec67509561af202ac055005201f2485c3112725046ea42811b27b10c0618086f905e6000415b86bc920b159494148ff809241241d585cd0e3123ce30d80a5081d0046008913c91df004496148e780224c52460c0111c5522e60088cee8d2f004434b414d80220532448c011296d21ce0089062901f004493546a780221a9a3d7c01128ed1e36008951e8eef0044a3f4775802240ea378c0112949055600881548c9b00445e545e580224df22d3c01123ad161e0088fa08a2700442d340258022009224fc4350b2a103a217c56b0e510f563a38022878301041ea429f808a481a041c0430749016e13c874c80a7014c02d808307c236f2041c0530bde000402d81f1174e00040418e3480b7014c0af8e4b00b6020c71181611c2a4a4c74a408383ba392a029ce991d0a397c02981e90c1e1b9404181610b0d020e7428e5f1d32014c0f4860f0dca144c29080830b86010c80183a881070c047428e991cbe014c0f4860f0dca000417982b90a26148425a8cb3101e39da029cdbd00a6016e0008e3480a73a1472f8e9900b6076402983c1010617a40168e911c96016492880110dfe1bf436790851cee170c4db85a6810700b4378849f1d223a0473d8e4b2b6616ec2f280830eee1dd43d7866d0356403496c81d508a60a7a1e0ce851cbe3a6437c86fb0dca34fa029ce5f1d321be437d80531d0a397c74c86f90df634fc2f492bb00b61bfc37e851b0a26148430081d323aa003c1e084d90c9a0ea40ae84b880b7183c372878d00b60f7c4398ba680b7000418082f30572183c36d85250a36144c37c85211c82390c1ef889109aa38e402d84c5085e328c3488d48912311a400085250a26148492293b7096a38dc57184431c7e105c69c487383b6) (ReplayFast.packedGroup 6 0x2fa36cc287112917de510836c85530a1c1544347861e0ccc2ab85f706c203bc8b84195861e50ca071c30f023249c2010c3470df2003c00b80210652038c8dc816510ea28841b7895704f609dc01987e1121a065448a88d9017203b2071c0e306ce0da44c7875a81c70cb401083290342067c07182490c862694a4789ce849f0c3c93840e392620d44493832d0db211cc0108329068e02bc4a494cf0a96190c48f824f17320a049428077012603f43c387f9173a038a4a4c3470e9e263a36cc347124e283c0438965133a0c2c1ad87f3111e1b62493c02106521be4493834913e21cdc66091b9299e1f846fa80b91229249e0108329177e24c2010c00f003a031401046d9933e2522127c7170e321b943a740218042249c010824f068e21d437c89790db246e4184898306c21fd48d389329307068c19793e11312248a4bec32f131524ce9bb89328db325e4010824f065a0d5436c4979868e166c2d285930b4251ea4b9c1cd0226517249dc33512a1249e1a3893a8db31b642aa8951124d25b6187892a92772674493d37512491b669ba893a849f008449840e3932a13ac4c640218df20c8c3ad836706de46e43f0802104f2246a010c24f0eb60d9c1b786f9064646e43f080210a961c542c9800f04fa249c0b081e90126377c07186db16460ea47248e131d064a2473a40e38db2038c28e85230b26169435d881f23323f1c0778ec4924f093c0718dd480430d1c4938021032a120c7b84931868e064a46fc83f06c9008646f8347001e005c010801d126227244ab899d03264ffc0d1832f27c225f24abc34706de199a05dc5570175255618a93d491bf249c7b446d98346067c36c489f8346544a1a3c191068e26923f3c335066225521a3c18d0fce0c3c1b087f322da0d1a44ed34511bd1d6e0d0819f064609041b64347a89623d2127c1650df20d1a0cac479139d03b633280d72355026e298835c80b30c448bc91a703de255c04d8195033e227c7fc815f03023c047ca805901da093c44e875a913f067c82c8063032a178c164889f2679258eacd836092af067c81c8b7b210d0b4e187832f292a0b4c5ab47298cfa328a189c7290625238e0cf8906826704cc3948ba705d63b240c688e3033e2854483c53f061e0d841698d808e53063409988df272e067ca0a88e30e52255c19289068e531ce43944907920e27b449b91e511991ca62b28728924f02dc05c892692af068c0cf82b713fe044c51389ed0a721442483c19f0916286a480c7391f4904ce09983138626285247dc30f29810c4e189853f126626cc462431394220c4c1998b6886270c3c6b28b5713c619f44ab81270625228619289fe90f3537c94347e7866623d2189c1a3033e21e2099c1330e72159c50a818d11be008400b933302b6238c187831302c6044ca6243138a7e067c0b08da105790b4e33e87f506260af2099ca1b02660b4c46f819f0917122c33e955705791c8e3fa934c891714fc96e42d3833e237ca0a830f034627ec51389ed0ab60cd429c848b031a24043f388a10e460bac19282d3126e04b40bd87a3234e4dbc4664723866a1bd446f830f0346067c15b811302de1e548b6888f0fd605f422c87229143289c4fd954113091f9e2ad81a3033e1b4c4c282d905aa04b4175817b056e1e8c3cbc1130f2d1626513898b1276234c1979581283908463f987f50f22469c10894b2826725e448387e713ee156c50f853f11420cd41878195031a23ec9c994e1017e2d5c2888c830fe604b409985b322da223c521817d27f64d5c4b680990da21b2c30a85888fcf241c19a89630fce27ea4b1c907066a0c3c0cf853f12e62d5c288867d0d12044c15e896292e70cd43f34907944e288c29f81a1033e260c49d8907234e45e49ec8e09106a02bc3128cfb12e5241e18787f52726241a4c1c53f1366234a4bcc30f0346067c4bc8a271316288c197836316ae1fd433e8689234e25cca428113057e0c9449d941d11a525e619a887d0fe6223c4c1931d25fa25e268ac6d326c5260e4fb92f71305329e8b6888f194d33ee192824899df07746db4cdf833e411c5d482a302ba3f72657c31128761c0a521c1a3033e4ac41758a4292270c44489883499574f844574bbf82ca2efa653ce212aea4d5a471c333065e238a651c1132a35094e1299072979715543904bc58a6236025dfc6fb06aa46e24c4c36313121fd25dbc7fb0fe20d925dac7f327e92ebe93e815f05b22ea44bf4bad85463f725d4d0b32aa6404a1b6d55b1cbe0db25d3c1a3033e290e15b81271acd27fe0d1819f2aa20ae21b6c1a103460db419189fe86db24cc5d3836d14862ea47b6819f042e41325d4c00f003a03125d3c1a1034627fa5d2d04b20ee076c7904b77a08e3c5c0ed906c9487396c8dc85a10b26191c1b690c8944306840d1832113fd255e4b48a110d12285248fc64306524e321a3c347064646e2394c5a10b361cb4521872891bf064446f891f12ae26ac466818d144224025b4c18d11e9255e46f818d11ea2694199831716d21ce41b087f322da255c71080d911892da61998317033e0d843fa8b1ba2f2469c18b944e927f0cbc198893e92df0c5c9a687f5234e45e4a274907831a241a46fc91f115625bc0c8818d12b2541c46f4ae38e722702564c6050dd5290e1a98668945311f42c0491f831a23d448f88c4931f)) (q (ReplayFast.packedGroup 6 0x3642b186f51c421e8c29e875c915f036422f88230f563882455d2bd083d22261bc83770a161eac0bd480f901e222444f48a78a8628a2450c1911361227e0c889a6913b274423688c6901f1584407489186f20ddc28587ab0f3e05f40778170911314fc1bc83770de6158428587fd12151fb697087ec90e7159c39c8580901f064446789ad061e50ba400c56101ba0dd41bb846908be208c3d58fa28d730c9c35286b88fcf036c06c8b14805b0b2401647b382aa06223b4c46b156d140631885010ed11ebe2fa87a5a3da25523aec37706f21f12389c31d0eb91af62a394a3230e044c445953924151a9e31b801c8d2f0364565464d88624142172c5750aaa155c5ba84ed16b908561728215294118c619f84730cba2b72315c3311c3d17d629785f48bef1324262901e8bcb1e6435592be8097012c3e545e1840209ca2d6c2f52375169639c88c88b3f407c262902483570a8c0d5459b8ce21b7c92b41ab8f6606aa002c0051441164e00289ea8b0f001435e4513800a1c4a1bec00506f9074e00281d2880f0014477436d800a22e2189c0050d2d0536002814c8573001444841a3800a21ca0d0c005101d067e00286a682ab00143d74133800a18c2033c00502a900d6002864c804b00142f24021800a161a00ec0050a25005e0028024801f018c91b4005911200d4315819f0b22076400780170b4a0014010801d0b3e2894823906d2162474c8e780950fce42941e2806709424f2c40090150bc242ca00ec00500420ae40d08359006a003c0d1819f003a0c9409980c51ed2064c05b93e1126e0b4c491400583420d640d18313119a001409988e303260cbc65540058626233444480350c56067c2c881d9001e005c2d288ab0b3e289482390b123a6473c04a85bb0d121a443f390a5078a001485943138572222401a800f033e00743878329018a1e9445342b9911200d4315819f0b220ae420386e506260084455836d208e42c40b08bac862722240d0840706260d643a68bbf0325101e0cf80350c5616442cd81d90b2618221b6c62b006a289215cc0350c56067c2c8888903b2166c2c981a325aa0ae20d0c035001e00741b681a1116216b419080af018e4e3448f862529e223320d0c889006a06841b48e5f0bed06861b6802113562284010836d113e00d40cf81a1080e090c17585a5006a18ac0cf8591111200842cf889c880f101c4d5489f911200d4315819f0b2206842d285ad04820bac19289a9113b25644ae897719be42c21b6c035001e00741b68925018a55ac4584889806a42d23f3c035214d1d8626290be8ccf0c2ca19462b806a2ebc48d45ad806a06840cf926106d9168681f85a1213a076c7a845a183c207747884589a95e1d82189c89d0625122e845905b03b63cca1b5d0f32116077482d42d586362104315888885433ba410b8f5a80b316b4706904503be41a201ac0351486285201ac36b05aa00d402c82a1034223144d28a1b11ea0d9c13b91f50f2a24ca1b5c0590316269201ac059006a2efc1b589a4806b01641508017033e007446289a511ea0dbc1b5827911b2246c28e80e51c5a4eec5be80d9006a382a02cc2d506b215c452181a3033e064c02c93e109162efc1958907065e25fa245c3590e9a067c2c48969120e122c4be4589833e25bc2c4405994860b542b88359033e01643a688a112d22c6ca5f40598542083c16a857106b2064c1a888750b36164c2d281a30df600449f0896906220d8c3fd87f100b20cbc5ab88ae85ab16842cd85930b4a51ec16a836f127d0b563338a43113d0a8650c82d512fe290c150893f0e9a199c4d28a150fce14c41888d8106c219f43f9888f11a64bcc3748a1091a71f9c18883610ff61fc45ab88d2927f290c18989a48543290c150889f862606444d242a18b42166c2c985a528f62da45ce8bbf14860c944b4830905aa083c44f8533127e0d843fd87f100b20d944664059a4e2045c08a811306c21fd43f985330de6026c6c082a10cfa1a3c34287911906185c02c489f913e26925cec193113f2da40cf836f06ce0dac13d88d90a3a1cbc48d8e2d277600d474142d5973a0b5444f4b9d86ce257216aca4303460c4c4d2836705a92dee1988533176e0d8222bc76108ae1fca5b4c27f14330dbc74b8a1896af14c41b24a1986de0d9c1b58a18969746f4a664a4380422312513c3510f9d28960cf8b7694474f546b84a218e820c8c4394a1f8a961c62507c1b911cd27fe080805d0ea527ee384922893ef0a4c9ae486f90be21ba4f8c3350aaa2d2a4f6c56b0e660d4c3964511823214424e7c56b139d278e70793f4930b0c2c4c249b988e626e2180c6fd0601089e000822690970f3c42549cf8296489a2eac5d52b7121862a0886093931524512414f8ada053a4d9c3211625267e1a18940933b15049814109864e04221c6c1e9071926562a594d6931f16f4ab141ad854606b2182c2f7060923ce39c93f6885b10b447943c18b8a0f024c6c63b2879262e0008db28c630594a4341cf863a18c20ccc199039d26262608cda930b0cbc9aa41ef862a07ba4c1c12327ad25e617f928a92cb0bd4a0c495784664f72378c5bf1cb10c1618286f0929315ac498c3490e6e1cb2493c7330fc524561a4873b1f49243639a92d291b306840d186fb06920c1a3e7c6f90f9d225605c94f08fc30d4c183475b866a) (q (ReplayFast.packedGroup 6 0x23da002c41b05ce062c4818005115e142c48a8b231259142e20d82e70316240c00288af11fa139c4a488f088371bcc00282e7115e14cc20d818b122a24dc47e848d09e223942a989090eba044c41e95711249106e20d82e71165106e18e86f3000a22bc299837906ee154427384e109ca242428587e90eba044c3cf888b107a4f648c387050aea02bc33e846908361fdc39d86e88fef27a44ea875f13750016173800511710dce457853308f20dca173c8af0aae14cc1bc83770fee0b9c379831d0a161fa43cf888b230e21b44f247f78fee1bcc173c2e7142d1fde17388af0aae14cc1bc83770fd2222c43e87f70cfa461c50b487d915e155c299837706f2142c3cf82e702262424a64812712e11fde45785330aae0ddc1bc850b0f56228c17387f705ba0c3c18a831d111226b44b8812d11d6261c8df8a0d13f91fde25d837706f222bc29985570fd2222c17387f70c4a382443e89d9072648d44df848d09ca27f243ec8af0a66155c3ae883d13891fde45785330aae0ddc1bc850b0f3e05c4057945d0eba20f42ba84690fd2222c17381790fee38244e289d88fef22bc299855706ee0de4285879f02e202bc3ae883d0aea0b9c20d89d90fee264443e833d128a2024494941d116d21f645785330aae1d7441e8575112222da3fbc37706f222bc29985570a161ff49c942e790fa0b9c2468549115222b42b588bb0fee22d438a869b085e161c26a48bb8a9231b445ac2eb1f4922a60028a1d116a0ccc43e82e711525304457887d0ad60b9ca72914c916b21f44568949134d22b60028a1c91531524002830f062a22a439b877d12e922a62a4877d12b517662e683a285cf21f40ba85d90326228c48a82e71195228e00282e711a921f6457887d05ce24ca43ec8a310fa284a451c175164617640c9487d93e6139c45742e7915e14cc23982e6800b22bc299837906ee15549c188930f4620f42ba889f115222b42a4800510fa22bc299837906ee25bc3cf9383107a22d40c5877d11fa238427894c911ca044c9c088e90bea228a45ac00510fa22d40c588fc916b21f445784e71167062c47848ad90fa22b40c588a9000a22bc2aa853306f20ddc9c1883d0aea1bd43f4888b12de1e7c47e890309e20c7448493d9230e14ec47281130cfa505c47448ad915e1554299837906ee4e0c41e85750f46224c44f48a9800a21f445785550a660de41bb9383107a15d43d188930316227c49b4005915221f445785550a660de41bb9383107a15d437a818b115a00144768341112222d427588ba800b22cc43e8741115222bc1bc837712de1e7c9c1883d0dd21bb435285f9000a233c2fa88c6915b21f4459818b0e8222bc1bc837727061e8c18a83190dd21a9447089211c4226cc45648cf92be14ac4e148b391520ddc1bc88af0a66155437a87e9111625bc3cf89e5142e0c74ac948a990fa22bc2aa853306f20ddc9c1883d0aea11a437a87e9111625bc3cf8b23115205bc0b88113015e22cc8c387050a7619f4312945d119e05e40c588e8919f0ddc1bc88af0a66155437a88a9270620f42ba83411122231a459c8cf12060d0445948cf831621f2459c8af0a6615541bc8377270620f42ba86f51122233a454c87d164622bc2998309062a0c7418c8971127250549f1857b0d5601eca8881af130e22a4922928313f921f6457853306f20ddc9c1883d10fa0d94459487d915e0de41bb93830fea21f24bec31f2a21232e45788bb09da232a4bbc6ab11d525be457853306f20ddc37a85550a1525ae27089e492130de41bb890892d3124ca4c4535850e14d24aec63f0e3125660a28a0c929f1b7c38141898ea2008a033c56d00ce0622154d1a1055123b647684eb11c924fe7d2842f06a639e249bc93711d924f64e38836926f13b447e4933917a138445d492d91e213844764925938a23a2400c8010e4122be2ec8a068fdb0d547ef42e786f20dd41bb88af01b2158417387ec913f4d5c400c4551c411766400889e86e70dcc1bb85d892470b2490c491f88120072484d4850a7e4a5245cc18b1211200640088b9116a200445c818d01922392394d179234e521439491869173063447b88b9118d246e2b29226921b00d400b839f096d23d635891b091df01248c248e389924fea45cc4711171236639f803291a70eec488858b00120e9a462c3a7133922e619988ae91630e941d18009254922be06c88b0915b22b449e80d711c11c461d190510b9a1c42454c6f506f20ddc2ad92f925ed228617c890c82af0a340ab489d851a4d62400c18d100223da35ec3930d7a19f4a3c953f0c4a0fc47d4480f8cfa1c1431294789003227440088a9101e11a423e88af1bf626442b080d911620b9c45c480f901e227440088a5114122a64598dfb11a9200640788af114a11a446280d9100222a4466c3531219231619988b186ea0ddc2b0886702f922be50e889d918e203c44e873f0e860d0406c89a714262054a25930b129e45b436287f313022dac1a5894112d52276458856306ea0ddc44e846908fa22bc45b489d918e22742b183410dea512c3d185390eb92276407889d0066231c2a285810aca146428b834103222314496899725e2512a462c3932ae23ea40b0946526f12276463856306820dd41bb80d928961e9c3b6889d08bd22c645888c691730de41bb853d0fd61e54a8789a69163) (ReplayFast.packedGroup 6 0x25ee2d380ac92eb17e42ff801c8f670d443d947898f1203f24b9d3851319251e1ce906e927b169c71d49038ada037c48181548cf7124c33d4903892a4ba247dc275035e4c4224bc497169d04e60a4813891f318fc35d48e585261f3a410cd8709d6354224bc93d06c9117617a935c858712342a39322827304fc00b40d3958615c40038929006621b41af80d304ee515a06ac3151709034e0178571000e2b0c494803310da120c472402f83160d7a003c92906be1d0c6c6800712520d7c56187410e6e00bc1a1853306de062c6128d9716c20c649b7879517fe03fc63c402f805e0d14299836f031630946cb8ceb16c20c643e1936e805f14cc612936f0f2a25cc0c58b60800f24a41af87410e6e1d0c561836906de001c100802f0316034c65b8b5f1b22363c18a87dd08ba1e546748955092e1e146ad40d3805e08043a087370e860c8c06980d50c861e149f48c9119a20df206ac533291621b42ba883b107a469c06a8bff16421ebc5a440d59abe255465d40d396c2365c65c8d93190a33aa003c35f06de0da449487410e6e1d0c561818b1b1a522c47c853310422d8416188fb0a6620ec41e916d234e240c33280d501a6251c63f8c3f0f0653240808139022e001a410cd8d291620844b9883b11f723ec2ba48f991f2190c6c6821f1b2613b46ba4973a2da223c3328c7b18fe4bcc62448f99b1a522c436853316c215d46ae883b107a45b444791a70cca255463d8c7f187e4bcc47c8c4892e3006498982bc9043208485948e5958623940748fd492df109424149038cca388463f486d90da363247dc4731b1922f606c89e686bf2b0c690835f16c20ccc47d88bc914711f41c983f886bf06341af480781b6201a448d1ed0be90d7e4488d8c84331f24185833103f208641af48919586228c69084730a660c3c44848a39586228c690897112de240a4b8c34716c125be1008929065214cc1a986f915860594ab2830706ca20f48d3950f1aba190c8d886770a6608049d4914f015e044c8db824904ea173c15687990d7625bc9b548a3958611cc690830f0a66228a4b7d5012ae11d66001875892d70c348ca495f83425232003d217000d256e19a853322b525160868498927318fc31c801c926f4c241b149339b2e4c1c675492f8cb2194c41842578392095a496c31502e113ee332916d1076155c29784fa92530f446ca4925a34e1fee41e836487a30f440c887fa924327e48ed490b8c4a5402463d1c7039520d61cf84ba8ff70f44561818d1a420c445b08333118d0f463fd835907a11fee56183d10ff620d4a838b5e906b1fec1e88835065e4fb46744835958614fc0438cb706220d846c0835d2352523c41a4909864a4cc23fdc7fb0325240e9ba8c248ff734843fd832f27da33aa41acd5b0fea19f46b98625234e4f64a4280af12e520c645c92548ff72b0c188836112061fea1e8c3d11a4236344188ac3121211cc561818b106a155c5b048358a622d842ba883d063a364c9b991a722f21c0c2768835125e521433e8bdb022623ac5f58339102604bc098811b2b3d2426561832104ee21f65f6887c906336345618909031611cc48547638ec620c2485c53116c2155c2ba80d9107601e49ba916d025a4b9416c8bea921326cc0c5873b16c21c346cb48cf919e2712481c7f116ad225e1b2889725c907fe3b181fe91fb0684a2348278a6215d4413884091ef233c2fa48f1a34e52b2474c66522da20ec5ab476f88f64dca1e8cd2103160f4456188e9010e31dc65b8b5f1b1e46b43b78fa291d32b0c2988c7916c222fe45f866487a3062c56188e91b2e2d841a08d8d0a620f442398adc91db1e6422548e995861cec0748fc711cb03649d248e182864872410c82116c92356a919560919f20f48d395608ee7155c3b98664919711f4a3c48b391662be21e4c55f07910b8e37e82e2918f0d843f9916d117b512c5b048bb8c5e22e642f882e916f0c948c547e98fd20ea2002c00513fd046e002811a8eb300143ac4765800a1d920ccc0050331001e00280068ea700143a9482f800a20ba418c005106122d600291828ec700143b14757800a1d5a459d44d185122be2b080d9100d0a7629b8691053922b62a1847d10e522a68aa93d8914731e42a9862a912350cc6cb4889a98e211243ec83d16ad21be05781cc90db11e46ae480f88e61402349d25510de1a4a1c0c80f0e050d1e1a3838081ff0d0437a8c4103f203fa410cb630d8a2cba3fbc55508d610147d180dd0cba20823f4c00d0931092e019824b23611e0619a830d2a291d76235865d284d142e18e943288371fd44854379904e2712163c3410dea45b444782c70f210dde13b802e86eb0bac28343738f461e0c096857c85cf0e5c9bc4005915e0dcc2738377000a03441ba88bc800b0ddc457837309ce00144cc830f115a0b9c2998fff028622f44bd841b06c90dde46388ad05ce1fb40688375915e0dd41bb837886e70dcc509441b9c1e52521b9c8ad05ce0dcc1aa88af06ea0ddc7ef80d1118e0de6239878086e70dcc457896b13e50dce1b98a172aca0b9a1b9c8af0a660de41bb86f3063a106c28589d106e615443f5853b8f2a20ec44093d90a7615d21b9c3731179142e4578553063a1bcc457853306f20ddc3f589090f2a20ec440811327b215d48c38705015e11a433e86252651106e4ac82e785ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f7a02bc571032628a41a880fb04020c940a287790ada1ecc0dc8057018621d45c982491332190c4e0815706a23f7c10080fb064a05143bc856d0f6606e41208263001215c4a2384db0e9a0ecc3db86ed1bd128a60ab805711f215c44e08193028a03ec3bc83250ae2484c26d8493140a19ac4c68de9076654144cc801d03760e548fc887f2a0128169098493028a136c4c3874d0dd21bb435485e9003a27f6335898c91f315c43ae80fa916f0d5437d814513fa4f9c47c87508ebb22dc0c940578ae2064c0a2856d244e015a23aca8908ea2a2a09bc46b157101fe1878a0480af1d742b88157090628a45098571032603ec0a287790ada1ecc091802702ea055c2608b1d1fe240cc6f48101078a023c7a78057026e01fa58ec0fb0ae2064c0a287790ada1ecc091874f16fa2c6e047816294531d742b8815701f628a458d8a1321d52c6e0c9887523fa1d443a7936d0fda23e60a28325288e26c426d95050bd64904ac788f928b128a63ae81571bd11d762b880fb01ce064c0a287790ada055c3ae87b30906284c32b86a50e9a43aa3aec57101f6039c0ab853315661d745674903936220da073c77f032621d437d8b9d0fda1534a2380e703421984481812329d9285e35989469387123426a8073244d2706637819290f71dfc41c887b0a92285c03d41578ae2055c0c949a5866a0cbc59c415788e614cc1b2883f0f0e055c0bb80fa82af14cc1b288450ffa0c3c07d8157134a14cc1b2883b0ed6154c2398a28934b314c1b049938bd2136a45bc7ed01cf06fc2d8944706aa1bec0b28325028a27f426d95050bd6039c2d3958f248202844d288b711f30ab48fc48d1a3621abc34e8b0482ef0d443bc81451fbe0554068812302ee058a41bca170dd51a1e2a58406829f1a1c6c040fb81f62a742b8814f0325117e2a9840508d6117a0a7cc6f029d13768d3852b1575053e07d814f157607bea36852a829f29fc07dc14f14ea20dc07d81ef0a660d9441d883d22da469c4aa94c9022655cc59e891925ca34444e78ccc854f044cab941ef98de03ee41b8a7501f6154c239853306ca20ec41e916d0ed6469c29589c111f203649728d1d00f2333c2b5812d03dd03ee41b8a75029e0f142b8856d08e6154c26e8533062a0d9441d883d107e1dac8d387d922f21e1ca64852b16be05c408b81151a32264c05780b1235a051468d83292362190c468867d0fda03440f78ccf050e0a9c0d2940f03b203ea26eca75106e154c23985710a660c541b2883b107a1dac8d39179299214ac5af8171022602bc51484dd1a36270c38140fb8eb203ea41bca7519350f8e299855327aa02e420294c305c20f8c41b4b05834249da0f7c1ef05a129e6a33933b2ae529d6299888991120d9226ec1451392190c2a586a12426136c0b184dd2a0128a63f680d1028a511c0f7c4db0ca20eb4232414f8ae2053c2998a29152e29dc23785530aea20f45b291a70a562a6ca64811322f20c5443d8aa103de1c0c221867d0a8e12ec23f865f20a528a60a782af1451290e2378a78945314cc2a98a27911215d2280cb290a022c124e5cb750a022c5a4e0cb3f0a562c7243dc48d0a920ca435189c9173246c443d414f8ae2053c0c948f992322cfa43fc0c312791c4e26c84d5029249fa0cacccb0a56362a0a7c1452b2e053c6818571029e06545be874f24260ca428784930e2a23e463644f78b8a181a0cac4730ae214cc38989cb0a66065427b47138ea227020a7cc6f0ae21214239887f0e262e740a28b2f029e286e7988a1b0a023152389c53314ea2df451485550aea20f427591a722f22c6c68d8a430c4a1c4a50cc201144d21fe43f8b9d08e615c42428145029e2864597d1b10c86152c110929f0892030c8c2414f82ca08041a88fdf0f9e2dac9cb82c10b2e053c14c4a198a6628645974b9d8e66270243fc14509b615c45be874d028a21fc00a806d02c52d26ac580432acd21fe21a87b70b2e162c43f4a1989d62d243338a1896fb1fb4a2392d116d7060426d4b69a18e3edc0788f2496cb2a7c2788a96808f011c8f84b5f92aa532408c8d08969332a4a4d8c3c965f065450d49aba32626aa590c4790ee52c6e68488f71a35290e64b8d1b27b207bc5214a7599fe32548d48d04945334745148ca09487414c05791a4945346a469b4a25944a2b024d5c9ab15791ed609f81490272169c3da4a25950a46a456a4a21955213ac55d4a1d94fe2aec8d48acc9397340c27884eb196a199c6c4495d82ce272a350c3290d42257250dcd0718ca526c69e4a199ab23474a4d8c74942f0ca42fc86e512721c6250aca2f147246a451f493d927a030400b4a1388d62aca508c30b0c5528361028246940f45242ba47e18df608043f049ff8aae358a4fec4db13f3511c9688ffe93e70a5c9ae49eb8fce3eca167c61f059d27a64f48c9d1a661a4468c49e9a41a327c3438c9693cb11e4686475d8eba29b24e8c9d909da27424ecc81514d5275654884ed1519274640a8a6e938f0cd470e437995162a3453a83792669270e33e89bf8e9a1ba24ddcad309da2b024d8c50f254d26b65518ad515a64f6c56049ab95a21a4454049a98c4600724d3ca3909da28f24d2c2fd28252666320863b003924f649e8016932f14c42968abe91db4c644764991840209d412049878d4a46c24c0cc7109da32224bfc0012a79) (ReplayFast.packedGroup 6 0x2fac26d4045891a012402284b68037128402b80110ae2121c3e9836904f60c842418ee323d230b437c87370a9219ac102924d03d6006c10181af047e0c1c9658718840b152424684b9096e1c2461e83ff0bfa0084102925d0c4530f692181f2985b1d1c37d856b03e607ac30181af04520c1c633922713ef12340ae84bb24861352243c05704f600442b8848703963b8a4b8d07509ed1d9e0a5808d0ecd042e08587470c8618a40a8410b8ad60b44085815182a20b62085c1b10c52042c92044a18942024c4fb419585ca20f48d393d9125a06544078c44894325c4250805704f627dc5df84db07d207ca3e9c27b0fa52efe13d8149027e07ac0d8893c93ef12844e5c571090925c6ab684a08b4706bc4b841cb80a60da413d84f70b2e2fac0e585e702fe0dec50081eb1afe1d1c06382290f9e006c14c41cb86d209ec1908e310b4650248f480c70452006c0e54767811227da280c629018204e40b187671afe0052250c05706d209ec19084a10a022efc4e54bc1876a01d25dfc0930182030c09c81632a0a1d9e061893d03d6000411487669397128402b827b01263b8a280c4a1012611cc250805704f615c477180af1396062c2998365107620f48b691a702e205b416e83150226058c09684d109a607ac6bf8a01000221d439b85010aae05ea4e5c3f907fe012430183aa8943015c13d80110942272c0af84db04f615c4036843524fe1edc2cb858b06f6537435d91b10e8d272e77180af01860304299813906ca058c41e81132a5112864e584a12ab1272e250805704f6004477189cb177e08fc0f549cb80a60da413d832109ee165c0f581af1cb608a426d8bc1060d1286239805704f600445f5806d086a49fc3db858b06f607b439883a3035e4dec0c58533139612843b98c7297d713dc2f481f293ef05844fb893c89ef07cc27b81ea977f09ec190814b02c6011492691f3003606bc0954baf83e607ac2e2900a975b169c1be4b13892a169c43d48758a9a031c8f492668023015c1908011162621d2023c809008e090a5d3d0a509463f74964955e9717414c79581db20fd21d62998057122a1e2400885710dda2e2c234887509092e2e008847321d52e0e2b8848308e62df63f38fd489432df425084a302c23fba5bed10d02c212947f64b6ba0ae2dac0ed8f2696d7421c250907a8723148c1c84b65808652225afd0f31e66077c8454b29a0a643940ee907e91f3519c4c6831280df4ae426a401180ae2ca400883770f12278447c8ce316b6476c038806f09b52d6e13b820106424c6c40448f984ee2d6a008c01111ef1e24074478d9c122dba3c4c18b00ad03ee318872080232d7c5948057122a237c335878d002226340c5808b011e24f424a8779027e03ec372822d12e903ee58e80770b2214cc23989eb07d6135c28685190a9e23b42ba80af0f1100463c688df16be2ca402b8741122a15c4239818b01f600441f695588023120c04785911cca0da40af801107ee1e6496293e3261d004600083b30dd64aa42e7877f055a00423c6c057122a19ac46f8b5f16521e344c6818b163a34ac37289752a0a08b4299893d01863b8c234887587d2136c09687e700f21d763ae8b148f1b015c48a88df0ae214cc24184731dc602bc0c588f70f1a23e458a8113297221d247bc5550aae2dc207dc0fb11ed2c762398b1c96bf2ca402b827b16b71814a1f4b3f8a4621ea59cd5990f452cbe95684da965315c4242847311be42a258ec53315ca1dcc5c348f78a662b943b98b8b171a23dc5c146458532471c324426f868a0804190880911a209bc3224b0980ae062c13d8571090a11cc4f54a058a6623e6a8e85748ecf059c3b348df86de015a468c2470b96090245bc6751859224e171899890f71484421830690eb036403c478d88e61d7406b8fb28ebb203c5b843918926210ca75801c82ef11e463440fb88f22eca07cc3e107ae3cda033c40501ba4f4a02bc571032631bc02b806701cf34b42768d1680cf015c54e80e7082203e403380fb0536083c2b8819306a21de40dd8fdf0372048c76e808f0086121423991111fe2414c251839081cf03e402b80fb0ae214cc4f2819301ce05da318c31d1125098e06e89fe81f315c407d80f90eba28140c940f980ae03e454e41578d4a16640ab850f0a1a135437383b307721eda07cc05711f218c4698406780ce03ec2b880f9154a1d4207cc06701f615c443d89590785019e02b8a9d00ce03e20ddc56d028a1eca07cc5710e9e03ec3a686a50df222dc1e1856d06a253540a286570f65019e03388b70ae21d4407d88d10a66015c4f286fb06a6535410083250ae2064c43a87ed0f1a03440aa9431037209d4a0780af01f2039e3c388de80cf22dc07d877f24ee0684a4180fb116e49dc3bf81a10d5206ec1a98201064a15c424280e70c8218445ad940f0486030413180670325224eacc88928c6311cc29985550aea20ec41e91a7103218c462c83e318ad2a962a4877c94370e5c81b490381b2036c58448b780ae2a74481857101f61d3c0c987ed10ea22dc3a7490381f615c40c981450efe1d743a686a51206015c07d85710eba1d344c389e5032631bc50d4a89864a4672514c46b15491e362b5863f0f1a21920acc50f284905460ac815112792746093957293830cbc1988a669377269c4e889ba90f721ec3a641579272)) (q (ReplayFast.packedGroup 6 0x4d9c0f581f3036617f4022866b0eee263400e8049177e136a024c3b507d20f9449e8447045204a2022c36904f60c841bd804924820114280411181fa015c13d81110ece07ac0d88150822303f402b827b064215c4088817f032a072c0f385fb0eee073a0e5c05701fa04440bf8011055e09ec0f68e31035e062c0b088f7290214cc4218575155213c4275883d157645e42a384b90cfa461c566874115950656044815f086a136a0bfc36904f60c842b5819520ea07b4718837b035e17ac0bf80891626072a0cac91504f60c840ca81ed0c0e19040e7c62904860bf447b41958ad60da419081b3035e0e44389837a8223015c1b48571090a03f413d81eb03e606cc0d78111032a165c2fd85e90eee1d1c8d886bb091a011499784d4832b004407e80570316520415785330aea20f48bc91a7155219ac4c6827b03e607ac0d981af036213dc95d801d0e8208b449e84eb02922aec0b189b1039e044ca648a82822315ac0f9891512e103f69cb878901d203f404980fd00ae09ec008832106d22aa40ca815f02c2023404484eb157612341c481110cbe4ff4121419580ae09ec008832100da489421a81ed1c6248bc0d7865f1626057c0b089b109d612dc55d40fd81fa015c13d81f30bfa07ac0d781b326ce15c4241832106d20e440ca83f9258a072c3358747040a089e0ae84da839715ac26a419580ae0c8413d81eb036603f40f985fd035e0da41c89367002215c42418789076a30f472d81950cd61d1c4dd82050a9200d425a8203279e1f3a0cac27b1cb607cc1b485fd064215ac39b819500920dea0cac1eb036607cc2fe81af072206c40009367185a21d207ec05704f607ac0d8857101fa2fac0e584db027e052409c925d12f503f602b836904f607cc0f581b30cbe06bc00883210dca17ec1c88aa909d62aec25a84bb02ba26c2016c5e30059006e11f82268023015c00d89b300ae062c07487b512de015c00d80fd00220c84047808b02be058449e845d06e100463c480e90f1203f400d87b5006600442b8950916d202bc06180c1084e10dc2348139090a2f0449e8167092a1de44298195023e55ca07ec96f00ae10e400d87b500220d9c3c480e9011e022c239893d0ef204fc4e5849500ee14cc1b2883f0f0e03f405790eb07d60e3426b836b0a1a1464476436792de015c21c801b0022062c074847321d6272c1b3832116be122c25780010466088c11885c51baa1824183859711be052c0a4813f24ba125c14c49cb83162c724b7c05708e615c4242801b031603a45be443980361ed4008805712de062c074832104f60dc417b8b310692024c0c580332a122da405780c1087211a409c8f0902c606bc0ca9505006925be02b832104f6006c3da818b01d20dc417a82f7166223dc4b741958a6606524b7c0e90ae212145b448f782be0584044935d127921fe644865d1b4d1ed602b801b031603a45c1461181b6036458b45cf91be182224bc0ad141e0922028c15d02be014409c43ef9f4a19aa063c2010532136429183068037015c00d86490ae2015c008801b018e27841bb818b04ee080419083ef0e8e1ddc8d887851012090c2e78b31015e030409c91c723b61aec0448071091a2ebc26b8da307260fe42a7811308d228121f7c01b00ae031c4f0837703160d1410083210ad6338c1f78b5b018204e426c852305b221ea1f7c0570036031c4f0818b212e1cdc2b580d104ee080419086110342124c26c814906fa1894239812d0a660d9403c883d22f21e32063d397018d0b8e2b584de818f015c00d82e3018e09dc72d837703160d1410080110ae21d1c3e790970c890b8e00d89e100ad031e02b801b04ee396c1bb818b04020c8439b87e1018e011c490909711a208fe9738298818f015c39b8533003609dc72d83210fc215ac1bb8201068a21ec0c580110ae22f34137848308e62c2c05788530a9a489c09f815d259612ec4fb838321ce51ac24b404784ee08041908046803708fc171801b0022015c2b880c7031603a41b7848307de0fac0b0815f0116023c49e84950ef2135c088856b0f0a1d1a1f7c483031603a41b4836f06421ed43a38d2b0a96190c1f483ef2a0a497426d844b027e21fa3dac56b0df6120c69583e920ea182432085c5127223dc21b80c312ba24f43da807490a71bec42948f7890625bc213824482174dec30440c780ae546400d8057031614cc171823f002215c4241810b0ad6031c1f5815f0116023c26b84951279031e29980c72ae6047c092815d178224f2063c18b08d2031c2768bb8847f23dc11f49398b7e43f246fc3b309b5044617e81110b4d01269208048821711cc08542d18ad60b42250c3ff07f2170c8384487892610ea171c0572a32272c11f410b82161dcc572423f80ae11cc0c588df13d5042e5c6891915b1031e5c4877315cd006e02b95190036024c584403f808600fc25b4049941a19a200dc05704f600442b8801b0216128400d8057002215c4246836904f60c840228ee31cb61214a3383932ae24f3ca75804900420ecc2fe83fc80933b8c3a3856b03e60fa426a404584f6030c060813902c600d403a83b517d5006e2508057002215c400d836904f601244e787470906152413d89cf06423b8c0a5804523d219ac5e08163023e031c2d380a505c608fc1d985fd0bd908fe2a489390e32188c01040498296) (q (ReplayFast.packedGroup 6 0x5e41ce891e8f131e24782906503be4102420c00d0012056a3c4c78903ba07847894789a13e076c7a940f9908203e43c4484187a60f741ef8f38907f43b479781df21051c967a483cd1e811a1e02683a685270a4c08f931e8a2314e428842ff891a0bfc2b59277160a1a6c34346e7864e540c50546958e6655dc49386a319e20bb41758adf0c6e007439585e70dcd08668d394b302d6140c10c4687a8ce1c4a25ec4bd0c7a2c1434e8968897b3e5c343836d8cc649da17fc6ad128d08264ca854b0df2198433181a106da008424791e70e4a287c25e82ff0875068e1a987332aee20fc0d182ed0d2a0684104801c8d2b1ccc34a8ade907f198ca4647d98c7a1a1a10dc1f91832375c10d42438fb21f040fb82428de31bc47d145cf8b9e183a121c329048520d626d89b10b0e31b2413c11d0246005a412c19f0dd10676399934a82af1dfc0ab419b833606743c848058d120c5c5a547f78372005a0eacb95080a15840ea47d38a8212e2115c31d0455075632881d48f6b14f49d4479d8afe439238cc6c5126d18fe194863f0b821c623c4d10707b23d223bec201069623921edc85507b51dde20085e907f10afe2e282be8237040408d42718e7209c22ddc12d123506ae2dd81aa8ed705dc5344767951602dc5f34731840e005a378d16f18311afe3f38a6c8d77501c5fb4225844a2092121c24328921c62322c2dd27a918a68df8be28b33501c52d43ef844600620e5c3250d4a072a02bc46b00ad0d3610383ee829b0a341a681650f9e080c192814c85df0bf417782ba8a77501c52a450b99662c8c6614501a9e620ea0a6c6a51eee053495844f79a461b0c66a44afa5ee2cd210ac335176a0c44a7a82c7042a382222fc311066a4d3496687f5111e45e44a7933888bb0cbc1998b2c886f10dc55c44438e82166221ccab326de304a21bd375182d109e23c882687df0d2c8da4391863a14bc29d4389873212ea1bec47914d90de63ce936e86d719742378adc86d32b544208a6284df47b413743678ed6117a171cb6f10822bf2129d0c304a63eca158c479026d02f605c80bd14c509ee2a9826f8a5e2712131c473055d09062398a12847f0ac44bf423d824a20d2114c73f0479084619989a481a7004406941338df604ca102c319042101f62e6807c83e70c7422141cb8e6627ba0d9c33329c106c618e959a832b11cc09b40fd864e009438a40c788d6343203cd4071809015e19e8262808f26e4601403f8a62142a00dc3150d7d004602b8321007e09dc1a28371272e00fc00880570ae201e400d80fd06ee062c1a2827704020c843a3877713c21be43c2909706fa09ac0238149238e147406340fd86ee062c3a089e119c6287424680fd02d214748e88151827201c426b40fd8316278484b8377068a09dc1008321008e09ac8e393c9053247ec26a4047868a09dc100832113ea231c135401b80f2015c01f837703160d1413b82010ae2006c3a389e1212e396c32287ce80370ddc0c5834504ee0804190874113c2011c84b89211cb6234400d824080f3015c39b803f031601e44f08ce301fa05a429191d1027201c417140fd80ae062c84b80110ad600fc1bb834504020c8443d87e109b24b2c0ae9235143901e602b803f04ee0c8403c8e5b0fc101e602b803f06ee1cdc008818b0aa6245450985330aea20f48bc815101fa15ac0ca80d129ca01e20cac057007e0ddc39b85710022062c2a98915142614cc2ba883d22f2054407e84830ad609dc13787d7244e4b2c09689f710261cc454840fd8022284c2998057007e0d1413b8201064215c42a680fd067227fc0688bcd04de2c2c72d887b10a505fe8bc81b082a328f4517935f147d04a62f484d481fb265c1bc8a928093037453740459f4629ba01fc0570316011400880fd02a200fc5258049002204a4ab9946702c24b2424541298ae20abcaa3403f80ae15c40c5906b02a203f4246804500220c8409487470a92292c3be81cb02c200fc25c8709255247cc2c895730c1d04a602b818b02a219ac07e80110a6601240bf8a6d055e28ec06e812882a3015c2b58349032a015c48a801101fa15ac022834903160c842b8906b0366292c695815f244d03f60088057031607cc4dd81510022015c0c581f301fa01243768033144225d43bf8a1c83e7054402b83490ad606561f7872e82a3004402b818b02a215c483589bb0022015c0c580e9008a1d0407e8049149628840ca808b011e08120cac0e91a561b944ba95050efe08b45128a15127a27641cb8ba716d50546008804500ae15c40c5906b122a1cdc0f98de906d215ac0a8808b011e03a40ca8205927a1de450e41958022015c0c585530a66284c2ba883b22da06520a8c1511a56081483a83950c11081669590750c121bc42e085c5174a2dac8c98abc83e729342768a46825328ec0948341067a29ca0bfc17f11f1073e02183aa839715c43a3805706de00441908d2b0c1e05444ca95730c12057446f41518ae205420d9c56b0c1e41d430485c5127216fc1cc85c1048612eca338203249906c698b88f0832b29b47d18a3a82ff0ecc2fc85ec82a3120c50990a8808b015ca8c8044825327fc51d404580ae09ec022801119820d24335880514d90446a82893c81fb27f4024ca3b14da2b3c3fb8ab2808b015ca8c8111012603f408880570ae209ec19083690fa6) (ReplayFast.packedGroup 6 0x12342b585b906f503ee4838177013609bc0088953058623c4008891516de25442a9876b129a4dd4520833f01f5254632e8b7084df09bc38d801112a109be008826f12a728dc4dc8af484df2dc42b5893112a6256c29982630aa60f442ba883d091a09ba4adc9d107a1254e0088a3f26ea2c024a8c94d129f4dd451d494d9456203c58149378a5e015a47cc31d167121b640a8ad48f9b2bfc2768af68ed728e44078b5c8d7720546c346b98aaa2dc223dc6bb19f90f465b684ed16b10df62398a3a84df151c11541778206310a0abc26f280d040e081809b120e0df40bb8c8d02ae11ec18f80d307a215f6a55837287a3550462641cb851a321a0bbcc8d02ae11ec2aa8531063e034c0e58575107620f444792f729562c1a0abc47b0a66055c58a80d312720f440bb85552a8215d441d916d0f0604b42be8c511646311a0abc47b191e1d04591815718ea138463f447b962a2f4c4858a6c884f11cc9b9417782ee23c4645437d81360df42138b1514da0d3c0698c4d0a6215448df916d107611cc2ba442782060674645437d920e040c04d837c87a329c45918a6a86fb1cec1a489db122a0df41e88551084e09f423d834f189911ee29891bf026a1e8c4099179230e19f4a4e8262884f2bac51681cb26e50df648a84270aae1f3423d837d19162c8c35c8c4686fb14cc8df81350f46204c8d3837d0ed623c4538936f17ad1f362138557122a138423dc57118fa2b0c5e788f110da4dca213c91516322bac5888a2d11e215440bb9372836306c49fa4311938e15d440092cc82070c4447c809b0f9a2c5c18f8a6f020631cc2138bd501a6155c298893709ca15d4631846908f21af4635442794de155c213937318d611a423d86bd18c5040e081893989c2034a49bc83b107a45b498691bf051a313a3e6c7cd11f224dc5e98701272213c449c894789ce24a249ccc6913a2318249bc4ed18e1249e237857488371fc413d431191f214c404d8b150aae249c4a98c5f06660c44a6d914d02fa106c1888962924f026c47c8b150aae14c44a68c5d06660c4496684ed22da45340be841b8236469c20d411b80ba046c0b7490b81b211cc43448018aae45b4447880091f323e464484e718f1241e04d83c291f3322c5528980839711cc516409b8396026c0c58c5c91e3152c2214103820629ba0e5c1cb0136062c64d46798cf20a62472c47919591b9e26194468397062c472809b0dce2a74478835f09ce23e40e58d2c91f323c41af855108e614cc2ba883d286e34ba472c18b01362392478c0110316239654e89b91801011e0238a9e91c306dc8c748bba7b23824057890a900f1b2454a46e78316026c698880f153906060c0921a8a4b1b0c3698a9084b3149412c467fa2f2469c18e93d9290a1c1405781130c4a26d2315c47926e5189e2d988ba8b7319a42f584d4889f113c5e543698a96190c3734203815a0ae20a7c30d133505361018e3a8137053404d8a6c829b026c0a6814f01a606662738c8882ff4dc4a87414fa6ea2f4a081d37517a9026e04d814d1986239429981030f9a294a081c30f0aa60cc41ac89b7049e387c53d811309ce13b4521835f2ae629f204dc8e50136053456584ed02062a9455d410386b20d7c2a885330ae2139c2728ac515560c3ca3191490c5502ce60d895b1b0d026e0a688e50b720cc404d80d300220da204dc5b9062214cc1ac833106c22f143fa867d22f22b2c22f814f0cfe139c1af814502fe3ffc44e80d106220cc41b087f5234e1fcc5e2809b0b661bcc12793a9006231bc52d8a8d03f2189c05993610f22040c0cc45b995a216e453087cd89ce034a2dcc33106b24ffc1278ab709ce13c4276811306be2ab4ab98abe86d3154418885330ae20d845e28e1f0fea19f427384e5158a2aac2dc9423156905fe4d68369024e123491a8ab8829b05fc47080d30f9a201c5328987029a072c2998a691382299c539837d11e1201e0bf88e10f9a29fc0a681cb061e034c5478acf25ee226c3fe90168f9b2384069817f0f9a310c4c3814d039605dc2998c53189a23c464647cd81a61f342a8830f101e331c39980cf006619444038cac8f9b034c4c3814d03961f34a4d8d6c8f9b0c3ca4d90170f9a3382470c8e114da23840bf8a7f0d4a0c9c1988a5d03f255941878acf27ea093c37a87f30226502c3c848f18da64faa470c17f11ca2f4c299915b066a55946464693976e405a0d7d37517ad05fe0bf81af188500fe19a8531007e138423c8692835f29b40d793ef01a6322c626832f062214c42a8948f1c3e360404d8c6909ca1384234867d0c4a3184a3c8c70835f29b46458bd30a62456c19a832f191a2384626417f91e2034c0bf8a7f066233142988e451b02026c234847b08f219f431284e1194a32b4a3c8cb282ff23c419888f9159a05fc0d7890682ff0c441928359050205fc3fa90169243138455d491f8d561ba2486c6bd155d1a4e188855106c2360404d86930fe523e647880d3066215444a84693911e1a4a47bc33108e63912349c5b326c61c84365869291e3239453f88e51a4e0cc456683610a62360404d867d0556154c70f81b1055e508c55d48ed95824bdc54648e5861e2dea468c53306c9072e1aa81ca8a0f536428348c78a8e243243dd2410b16473243ac1df1f210b2e09a82cb2885214e14381c9237e04d41654843888e)))) (q (q (ReplayFast.packedGroup 6 0x1a64355835f0a9a016c15981f10c0a17ec00e80f308fe05740a240f38ae23b740b1830103064ae412084830c3e2c3202dc6ab0d520d440b2805b0dca347c0fa80010ee901de2228077030203ca03bc075088a01dc0c5835f294e15c4079815f16ca080c169847f1a8e559c2ca89b285a70d7c37683f5028b09044d940f3831601e403a80cb040603ca03bd4a70db601e4299818b06a215c426081451fbe26dc0dd80d101c2048c76e8b1b0086010423f807706ce031c239847505a61da21b3d11120a63fc42de91d916920f5c3db913480ef01dc33e86e509b60eb41b38195018e11cc96e876886cf15c423f8b29175615542ba86f710760d9c522459588e628a2079c64b01e5111603c818b0ae21d2c03a871481e715c41208483050644e407982aa85cf0af496f874d0ddd06060b082bd00820b9a03ac07900ea062c0c08571137d0b9e94e86ea85830a0c134418180ea01e40c5867d0d5606044d6835f09ca138412e80930c0a07c4159c1b506a2059400082b30daa0ad44da418180f201d435585330cfa062c2b8818106be13841608365107620f44479179230e339c97b8d8a85832afc56092dd153509766a18aa729a2301a101c571031601e43a64181828a06ec0918b1b02c6484c9d780430a1e147c07dc485088901d612e8079031615c4101828903760d7c2a9874f29fa049ca0b940d030206dc299807501f6098c2ba40758572031400b87b3011201d428c83bb0b2a26920ddc7790375080e12e807903160b041af8553040653f4093853305ce060426f80fb0aea11a4212826289bf53f415c801701124e3a07dc0fb015e137a173c0790a66049c2a9818b06be0024046839f244602bc26f857508d20b9c13144df8a66137a2b6c1b51435137e41e91a712a21daa160c3510ada05147ef877918de06ec6dd8123011a06d458d82c109be124c35a957903e110961c995710ebe145ca32937902be023c3d9420380f2062c6dd874f06a205147ef87790376048c101425d831601e42b8874b050642d2101cb1b0582136a03cc079030f0a340c34079884a1a9412e8289064e16640658203084a097403c86a5031626dc1af8ac909ca1384553407988e6166406584250d4a0974144818b136e0d7c19384e100f2080ea7e93e3024e321c0c087b328ba0bf41014599884a1a9412e85991592098a2ccc5990a661094352825d05120c9c50f8835031626dc1af85510aea20ec44784e111d9166621286a504ba0a241938a1f0b3220d6a7e93e30af606043d9843f01f60ae22ccc18b136e0d7c27080b38166345a12ec42503161a944db825d106a0904a53853306be15442ba883d234e13842cc8ab0906b11cc12e8425294e062c35289b706be138403cc5510a6615d441d883d108a223c8d387fd106a4bdc1b1807884bb062c21286a506a20974141828f24b6037c0708155104e0af40208edc936f15b40a287790f66048c94d82bc935b0d442b681451fbe1de43d98123011a3b7203cc0791a2120d666e950f199d1d3e1af85711af6344c27384e1066a14cc562915b183914ee29d8a988e2f2fec2768c02884b062c2b8874f106a26b421287158ae2090424190ea884b0c9c2a587150d3a1c5c31b88390df20d440b28571084a43ac131809312a645ec0f882b5055a26d618382070572058a212c69d0c6e152c37c8485084a024c4a9818303e20ad40b149b3a066132489f49ad83160a0c2b8874f216920d62b681450ef21ecc091959103160a0c2b8874f106a0904a2b4835850615b43bc81450f66048c2b8874f064e152c3ec87150d3a26b41a88145106a09aa4d6c2fd2b06058a3b3c0b90ecd256e5f8937515212156520936f160515f618f857c9097044c4ad4849a2ea21221bdc66306f51f662c5858d0fb121260d0837a87b70f6c42a884b109106060c08154934b191c0e6499b8e664f7a4cbc73b0b71260681984c722491dd634c82b30ee925fe287932692f71aa434c88fc92e306dc0d0496f84d21cc417e8f768eeb1b543ba47318e6209a2470c2fd11c20c124b1cb5f253a122a4adc3190a6605ba3b0c7612199254e2fe86030039060e0b2818292a320f48d3883b111e14cc9b793d917e64bdc61d42df836a0b7c00c494d85fa0a44498c1a104d521b61a881652476009415d484fa60a553a3b5d3d92966298235ccf8704d916e618f91e288d701cc37340fb840e38ea05dcacf26ea30d202bc737107101160698177013601145b08057184a02ec5614057813605dc483804516c2357449488f11586001c2dc88391ae901160bb80450a5e015c07d426f88220aac8d39179280e382453040fb920e01140bb809b002209bc07d8a3b15fa213c5b7426f94762bf423c86b926e503ee00887370822032c2b8846b09064b8c7be404581f605dc0228533002209bc55946bb823605ea137c55728e21e8c8d38438808b026c0bb890701f615c4022826f0d760b0c4e8874701d2098c24280dd1fa91aee00886bb067a155c06e817d0f4623e48d3886d26ee30ca137c90701f605dc022801111e22a9413745b98aae51c43d184ed234e4ddc618426f84de13b435d426f9596369c8c08c30808b05dc2b58931122a1bec0088571008a12342a3812713a212e4137881f04c612142048e7d095501162dc804515764dd460d404591f213b433280448b7336942768d8484df) (ReplayFast.packedGroup 6 0x39e18c853302b613b40738da7068a007c565944504f24dbc3e18cf482b701e4042815b066606046c184e71aea12f49ff8d56830314cc03c80850aae13b42708d93097a35a4a0391a7107a281a0adc079010a060c0c0815a810b0d4c39986a52582068c4cd850d010a1cba0adca9b02b6007a0c1c557084e060a0c0c18102b6039a0c1c0790a66155c0c191a7107a15d427684e1158627b425e91488307501c0c187332582068c28694051531060e00f815b0a762a7c25e84e31585056e39b85b880ff18a45fe407980fe01e452e407f804a01e403f8a3a820b06d400b407f80f214cc9c5807f159a2aec379863111f2155c56793571c42116422a8575107620f43f591a7093a516a03fc07f1b0a13842758d4f020a365203fc15b03060ccc5da916d229a04b490e807f036235d48df8ce480ff49dc08284db0cc64a0403f81628307345c27084eb1a020414690415b922a04864908ac280b716e402d407982b614cc03c9375030e048449483451d92060a03cc15b0a664dd42ab8347037a01e449484e117f6307c18f84730aea01dc41e833929562fa203cc915113a01e20dec919186906ee1088360820b1dfc082927682b74dd40ad4105a906068200fc01f00b60414093821f0d62470c15e410583022b2c0c0810482774ddc3ca916d1b2646fc67a4121868e1c5a02dc05b004a14cc09d81270376048449481bd0aae07c456884f1155a55cc55b8769149107c609d812700b6048449494bd0cfa00940dd81bd0aae14cca5d888b0fe215d40e7c46904821af413141bd947e28f49c884f1146e274451a4121837604ec02d8533023a009427284e715a228f454f8aab2722048455a8a910d7a04d42348812837704ec093805b0a66298452f831d09ce13c4a5e892914ae19f44e8870314b2106c445413b80b64e2a082c4ed1575016e9ba8181020a016c09085330276225c5f9413b80ee0d9419c813b10790656299889717e104160c080250a662c0408287fa8303060402d812126ea14cc0c1c8970305061e27084e71839060e5f484ed17e1048618f8121003d060601283d0827745e48d393d9230e04ec3b3415b804a2bf2082d1a722f24f648c38105027719f433f4121851a18d208ec35900b5041605c80b715e901e644b8be280ef11cc06c89fe80eb04d40d9401f80ea01dc09189630ae2009403b819300f2057403a836f003e34ac30788df0c121abc2df89b128b1007e2b8802500ee01e437c875501fa049c00f81bb000d01de0b1812d00ea01e42b880250326267c03b883912c6122c5af81bd24ea183c304877708d2060c7e381050a66204c06c89d4820b154c3e69373134d01de2b88025032600942b8875500ea0dbc00f8d2b06de55e435c9071032901d603c86f90ae200943aa801f023a049c07e813b0a660414172883b107a45b444791a700ee4fec03a86c509da2e4208ec079003e058c012811d02422a94096813b0a660414172881310762e5c8b6878282772b842768ae6824304b42b880250eaa061c420828306de549c1a28839051e056c3289214823b15c44cf819280f315c400f8747024201e4091896280f304842b8801f0e8e04740128163027601e424694bd0d66122c5af915d0c1214342f49282827721044b140798ae20094090805b068a007c3a3818309162d7c2e28f870c1201e413941218276049c090413b803e00946bc813a82b721040ad952705fa060209dc533024204ec08294bd063a15d433e8e72837735ec5aa84e72a82256a0cacce312ca549a0c3c8412a4e0bd414781948307338c4b1411d933e016a07ec28d27ca03cc413401f81fa15c4012801e81fb03f4091812700b6048408e836f12c5047601280fd024e04840ae8123023a15c43aa8353030615ac0c38d2b0c1e4a74427954f07d249141da88e70b7e2e2c39880a904820a7c4d8844a830f03f4093815d09b6060e494814589c2139c6c14121820a2ee4276818281fb058c02d94450ae200943aa8353030e03f40a28121032a2124abc8d2a832b21040ad95271b46496a07ec35306de03f20a2c05b030e15c4012875506a6051469541878ae204140c184ed1772139c494848d10921accabc8a170906439a0c1c553149a4dcc5bf41819b4609ca00fc01f032503f6aa28b5e80eb01d45bf401f8e6e0d1400f872d0cc6198428680fc828b55e43048597129a34a2079c169069901e66dd82ee80ef2ba45cb92e514a1016e2b88193004b062c02d802512f601e406f80e1104e0af403b92df0dd501de012805b031601dc03cc97b06a23ffc0ae82bd05de0b045c78268804b016c0129455031615c4a0880df00f2209c0a28093011a06ec26f835f09ce13940794145864e037ca2a83512b060a0c473894d00821abc15e413b97024dd4527402580b6062c03c832700ee3ffc09d814102ba0514a2386630cc2009443682bd052225c20a2c32706a20a0c4b786af0d3a068413640f389c2350203cc571031653bc02d407781be03844138edc80eb4ddc526405b830e01dc03c80750a66062c2b8805b02be024c0b0808d037603cc173818b00f201d4299805b02be01dc049808d037603cc044891106be15c423f867d0d521aac0e793c32ace138412e40f386be15c423f874b1366065406384730ed2117c91e405b80b6111410186e880b701dc03a8079031615c422289ad0d52)) (q (ReplayFast.packedGroup 6 0x38e068847310d2038a059c1ef003e02ca073c18b13da0cac07340eb83160d545ce94470656484c05393ed167d039e1aa93ed24ee029c59f921281c7007c5ee40b389da2a0202dc18b00b602cc02d8aba80ff062c54d405b8a5a016c03f852b234e20f40c58365153901fe00f818b14ee4dd45ec407b831613841af405b80b60cd407183350aaa14b44b685550a5a007c529807b0aea0cd42aa86f5061e14b41278361093a1fcc3f5888f089d01ee19a89e280b7007ca36805a80f3007c542937517c1016e2958a8527e62f8202bc4730ccd009697b915f06c5007e29980790536007c022809b09c22d6414d801f008a139403f805b0206015c0fc8079004a154404d81270d565054a2e81a501d60cc41868c191c3e086c03d87f508d21894057917902f2039a075cb4316760b54a0b8b3c80ff0a6c00f804500b6015c03c80250982026c08181f5282a087c0d2862504362d0202dc31f00ae01e414d8025003e011404d805b0e760d244a584e100fe4dd451c405b863e0a6c00f810300ae07e403c80250136016c0758c8716de0a14379831b16e20cfc1bc8a3a81d70a6c00f804509c201e404d8b5880af015c03cc5330536007c483810901d60a6c012801f008a0c7c39d834906e21394270807880ff1aaca0a9531294d01e603f829b003e040c19e8025008a154403c8319027604148c3867d0dde2aeca0a81e5294d04ee55f8aad0d565274a5341098536007c48380eb00fe0a6c012801f008a040c08484e1063e0a346438079157e15f456041098536007c02284e1063e03ac03f802502060424643828503f20cf409d86f306361f043d191bf29a62a3a09dc079283e33da084c079157503ae075834f01d601fc14d801f004a011408484e509c215c43a68c1b0d56529ca4e8c08823b0dd4a554109851a01fc14d8025003e0114260831f190e13840d8857d183d03ae075829b003e026c2b881930536009400f8045063e1cec1a4837104fa138460d86ab2a625052075c29b003e011461a954117dd01fe14d801f120e016e0ab80258536007c04d802500b60112012c5330536007c02284e70206042414d801f008a1394273807f02060cf40128127093615440758c37063a04148c3410980f22b2a075ca5f181619f45909417182901fe14d802502121ac400f8103067a049c022855109ce1394a5e829102f61e8c8b691a7107614cc012829b003e01142a8825d0aea45249bb9463155501ee60c8dd7029d01e64d794d2804b0a6c00f809b0ae2064c4cf829b003e0114260809b004a2d5202bc29b003e026c57e4025830e13042b884e702762b1200fc0250ae203ac0128079003e1aac093807f00ae23ac5a0405780ae15c40128079003e080ca53807b12521544299807f1682265c0ad883b107a223c8d3826925ee215202bc571004a01e400f8203294e01ec494855100fe049c5788977132e056c577850116e1007e08e801f00fe009402b892900b7139c5b640578a66007c03f8079004a20e408480070aa2016c0f8837d107620f49b9888f234e28f45188a3325e6015c42a405b89ce2bfa00fc079154a007c03f80250ae22d0402d81b70e8d0416440888b22da45640bd916d0de605f40cd811a80ff01e4082855700fe056e09386ab06fe0904a0b826280ff00942b880eb288a056c03c8105294e01ec494883b22da46fc41e826900fe265c13c8ca717e901ee16189d70c0a01ea148c12d2b2a26220cac19514bd09762738c30820b007c0ad8079024e15c412e829105f61d1c3a8831f036e24a414f904301e60a3464893e502090a7e2738cf5237e1e8c8d3937715950a46012829084bb007c0ad8079004a15c461884e71252064c14f81b7836e0974325429f82b600942b887470523016c1e14269a34e4ddc547425d84f21bec093848d0ad606dc40f8e5b087506de093831f06f60974134940d057651740db8291034226a2134c27906a61acc34f893084bb238434f82ee82b701e4012857102b6080e591819282b701e42ab80250ae207c4075815b00f21ac409382ef27f20bd45528839000e042441d916d237e47d467c805726ea2a1a0adc01f00f22a9441c80070aae056c41d81f186fe06d4a318262836b09041bf415b80f24fe417a86b1024e0bbc552810922da01fc8df805704f21f745fa4153865e2cda073c2e3169902162708d1c80f300940738afd00f2054c042807902a607c4073815b03623094270954117d106c661084e11851056e299807902a6039c0ad8c01186a0c3c19981b482b7155c478815b030309042ba415b88861434287883b280630d20a9c0e7186213b460d40e7804a039c03c8153010a07c40ad8181036207d65ac84e116c106c610881b127fe2d320d8c1b1168d06062758b5882b7039c0128b4100f2054c0abc7412695054e01283d101cf039c0ad80790302055c0a98d8682af155c270815302ad07c619386f901fa236a0dad2cd0aae14cc4e38575066620020abc8211b2e06c40ab8d6c8303039c1a38abb01ce056c2768da702a714cc199830d0aae0c42073c15b0aae01e407381531a2e23c455d862b1aad054e18c85331a2e361c1a28abb003e4dbca2282790f2a054c67240e782b601e407384e1121606020d8c77f0d4a0c9c50f8637030725d43754181959e2a740c08ac30886501c287850d2531060654e88f11565) (q (ReplayFast.packedGroup 6 0x14cc0f7854701c2298452b81f58d7a0e4c2348575107a469c8bc820883e308ec0f981950a6607bc070823d03ea0e4c29983650a8e20ec41e916d234e45e410481f0847b038452e423b805e038457e41f381d606540f7802f01c2007c0de8bdd03e6252461241f383e6155c2998a5d08e607d42ba883b107a45b48d388b3054e53220fac919181907ce299801f15da28ac57c8af3062a0d940fa9572837b03840f780eb164609720cac1ef005e03840f9823b037a24a411e824f139e13c40ca424f8a6613c452f8919187108f62788afe837b14cc01780e1047a2bf40de8a5c847b08ec0f980eb01c225242788c26847707cc070825c83e707bc0758b230a66151c01780e109ca24a448a8553124e20ec41e916d03e607c45804203815e189411d41f194c2513461d40e181c207c42998557048215d441e91a7280e10e20fcd4172ae2123c35b40e181c207e40f78203049e4dd45668a79128d03860f881f903de080c075824f047a096427393750a66155c56180e1109655ca11ed375047909669ba8ace849f4dd4565423d9292086e2738ac2840f0a1c14a92e483f307c429981ef0406155c0fc9391040e4dcc2ba883d1566469c8bc85470726082645d822a83f34dd40fc420788d21af41204203a6ea2aa410181f103de155c9c887010ede2acc10384e51251081e2a3853303e620f415785748407080c0f884f10aae1dbc565420383e2155c3b781f983de03ac5918acc83eb1e5c41e41f1805e253a0f7c1ef020a306a0abc47926e1053e0ab814e820b04140f784ed186104160f780eb020a24542708c24820b07bc0828a5d037e30d2082c1ef005e28ac00f8aed0a5a04120f7d37515764dd49c4937501d614b4017801f1476155c53f84e11586245456780e10a5506fe2968918836f2dd42578b62836321442ea419f89c2345a0c3c52f0aea11e452e4179855252520adc4e116b104968979107083a3dea08fc13d052502f623c80bc81d700bc1e140e18f2a469c070946881cf0cfc1b540e1a2da223c44f40df82d205e2053c33d01ba11bc4ff4079a2da223c4718782808f04ac0b384b0806b33441a58883002d00be0c58079008e25640538241005e037c05380cb006a01e42b884830c9609fc8608f6b0556038406880b910d2304a070d4111dc5037e01a80a700f2090406585710906559413f8f6b09ce454201ac04700f2256405382410ae2120c08f80e1008e037c01a80e700f20d5401786e701d6049404780930b260ae4141942d052e260417e875104d605041c481a0824b038409240eb8aa2029c2998575107a21143fe84e501d505060cf9446824b037c01a8edc823f01e42b887ed005e15447ff815d014e039c299801f0656032c1aa86fb008e059424182410aea20f442287fd09ca03ac092839b07320ae4a238207034202b4183867728b903ae8d3836308f5039e05380cb00f2011c2b885490906047c075839b028215bc07383550fda50447ff846b05720ffc1039075015a5174206802081d701e402380a70a92047cab280eb0283511c2b786fb02ca0b3c2948491091e05541d081a081d7029c12085710906032c03c87ed282200bc96780ea824b1fb40a08ffe823f011c03c812501be038401a811e824b011c03c8fff02ba047e25d86ad0d3623f2053c18b008e31bc08f80a700f2011c00f8571036d047e0538079008e15c42a3856f288e53bc0cf823d01ce12ec25c839d091e0682073c11f02ba1eca03fc4e700fd029e023807902b615c400f804700f2511c9f3802f06aa1bec0b2812504fe1efc0d88fff01ce16c40df80a70726481c0c382d90531061e0c3830720de1c3ca8041b18ae2511c3df93e706aa1bec0b2815d0362061ca0b84852151061e3858709030d0496023812500f10736a80881e836f511c19583550df6059443d87bf030e06c47ff85b127da0a620d8c14321f5061e18382591ff607320adc46904c60e4c9f3812502823ffc0df92071f52111c384953e828305040af9378824b511c2b7815b02ba049408f87b281cf27e424280e682f3151c294840b118d056e33186610412008417684bb23ce0e740d040798316011c03c8c6f06bd055e5318479182d053e299801f14c6305c5f080bd8f4a15d205dc57509ca11a44864079817609042a8818b017a14cc9b98575107a469c03c814f2a1e304a0a7c01f17f21ebc5ec407980f2255421b40bd831602ec12085510a6615d441e91a70a760c3c9d49433017a2ae205dc5510316053c05d893b26ea30020a7c18b029e2b3c5368a9d0f0229720a7c0470aa2053c0c5815702860a4c29984c1159e2a7419a9461049e11a41318113084903ee2a3800b001204941cf88c702c6147c01e808f01f5055e547937517dd053e0c58551029e11cc29993730aea21143fe83631801053e05d8025153904ee2398a7e821309949e7881e81d7139c2728aaa81cf406426390ba816740c4263912280ff13946a6407b99ee2c8c669405b866224aa023c04700b601ec0c58bfa80f7011c02d937500fd016e02393ed1576306c299915b065e3392023c05b003e01ec0c587ed016613b407380eb008e317a073c18b0fda007c0738a9f26ea300a059c07b00b61fb4296801f0166026c075852b234e1fd441e84ed06ca29bc071c3311d6102ce03d805b0fda14b400f80e70166038c082c9250a55) (ReplayFast.packedGroup 6 0xba090c07b01c504160cc822a80f701ec04f40fd8006361c49c8104813f29b440a80ec80b7016c04f80e318d21ebc0bb40e38006323204fc09f0006199427d80d70f461ea48bc889901c61c0429889291ada32b44e6930b26ae0c5c07086cb0da2195438187050d1e20c2071c0d709f6038c9858d6b1aba1b4c36184e109ca00bc6708d691aae34ec19487e30d46152481e883681c713ec0018d6c80b729b4559809f1586016c19e80e30aae03b4aa086f314fe2a3c18b834304c60e42076c003159d038e04f8ac30a62155c0718a9c80b729b402d8acd159603b454e8b23013e0482076cab3013e2b0c2ab852f01c702c453f80790fe6038a058c003150a04dc508405b813e086a001c0030df615c4076835300b6007ca6a8325040202c4076805b003e000c069819d027604cc07e883b107a21148d388190ffa0d8c54e8d0d0a6602e41f184210a2a345a0a0ca8f19a6543c670413b80b6007c0ce86fb01da0d4ca6a80f30006034c0a0813b01fa23d40a2414196662a3c1a38cd2827721143fe883b22da46fc1b18b40816302c40b2856f172653bc4bd865702aa1ecc0ae94ed034209ca099c201064a0d4c0b28b930df653542a586430fb23e5c5448132826b09d403b40fd8a6604d2079c32501e603f4146904327ca1fda02dc02f00b6034c0d18cc5028204ec0e789d31925073e02d8a7f02820d1c9f68b24834700bc0e780ed0346016c06984e71985073e0a0805b0006027c1af8551195a29fc297847902fd050602d8003193503b602d809b0161016e01780d30aa202c4076857103e20c2cab2853300b64fb40fc84e1049e233c1328141039e15d441e823d234e45e419794c9125a1c146708113015e0952132cce516ae0cbc11e424f805e034c27085330aa22aec547832f04c907e64448acc80b714cc076802f2aca0c2c069855100b609bc0fc824e84ab189412a424f849e0cc413cc23d16ad09be01780d309c214cc2a88abb14da0cc4132c1cf040708f42ba405b959a016c64541f9839e289a0f8c003016207c40f9c3150a6600bc06985510ae2067c54e815b0a8e2d5c41e91a722f208ac49682030e09067e017819f01a507c600180ed2aca34ba0efca3f01b62c620ccc51f10dd056e2988a9d119e3432076c0ed14ea056a076c0ed000634b20adc0ed159502f604f835f0aa214cc54f80bd1a1d054e68c8109927200ba076c4e7014d02c600183c2813f0044017407f8666054a025c34901da198c3244003805e000c13b837710ba00bc001827706422684001804b005e04ec00889290aa214cc2ba883d013e00bc00889290096139c664404b800615c403f873700960904241802f04ee431a03fc07f000600bc1908277134214cc0698135107a042405841358aa2139c5034109a34e2fb44aa8d6a80ff000c017832104ee268403f40ed840209dc19088091cb6224a03fc02f01a602c414d807f028a14cc49281f88163139c56540038316000a053c0d3005d000e05380030e6e15c4074824109063f543f386bf156624dc51d40a78006012e39b803303e5000e0c5802f0162029c536832101da268407686c10e76040c0bb801106420d241ac86fb049e2c5400187e7009503b60088199125102d62a88531119e1dcc23484e700fe051435e8d68814f00bc05880111252154429880a7119e0c744748473169a15d441e91a722f24f640b7878d230e02bc08986250cfa15c412a815a814f0c742988a3b1f4624dc06e80a7067a1e8c47c8ab3155227fc8bc8abb08d20e02058cc8b16de2b3403dc533117d00a64038ad28007034c07487e708e613840018ce518e209945dc40038aa20a6c0768003170e31340f8813528be076c0ef8f8b1f2a3efc42087ca800702c405c80b5015e126c18a85330aa20a6c3378665067a000c3d184e5234e5324089811500f61bcc2c187650052202c132838b19c233641c9941702120734701900680f701ec1328bc680974ccc41586ed0dd248fc2f383130c42012c12480af08e603b2025c50d0a2e1e6402584b681db03b44548c8a84d311e45a64265867a214a0dec1bd1a6a1b2466b4263a2da223c283817d04a24d5a12ecd1709c2348212cd5411999093e0bb91a918e108f618a8e1c8477197462e420986720ccc66a40cd8aaa14cc06642078e2610ba0f8c28703e1037e06f88c6812302442b641f186720b2a0f7c315054906f626084f6835f104415841ab82ce1df20cac1651431038610780e0808b0a6c0224187821e19e20a6c0c10299040e14d8102829f09d484940eb85fa125a014c0290eb101de19285a2806f00dc0d5402f805e038403b801f15fa155c0a78187107a469c137956101d5053e0708195182503ae4aa8bde80ef065407580e1003e01dc4a481bd181e2f6c56187a504f501de11d80e1032a155c0a783410a6601dc52e419583e606bc494823d0476065429981ef01c2007c0f889cf041229e4a33957317be2fcc33e8113062a081a104c89717c906be11e81f30a6607bc2a380e1003e093c1c988d1107a469c8bc81af03f208245ef41f9872653244968113015e07e4a0b85c7039906be07081ef03e608ec11e824f11a20e4c0f880eb0e76155c2998547107620f48b691a722f246fca388209035e2fcc412882a849f07c411e819501d603842b8847309ce302c39d9546847b08ec2ab81f3032a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02012c73f0a25007e0018086802314940144003804a007c053820f053600d400880030a62117c01f8056800700d40088335014e0c3c02d803500ae009400f8045005e0d44a0d8377000615c467b836919c222440a0405780220c3c01a8335014e015c02dd16125ed015e0128045005e0d44a0d8a8e8023009400f8011014e01141bb80030ae2015c380874d09ce097448f8d2c80af009400f804506ee34bc02b8533006a009400f8045005e0d44a0d80a70aa20ddc001857106d227942ba883b107a223c8d392f70281015e012801f008a0ddc54e4035804a029c00f804506ee000c2b880350e021d3427380fd123e369a01ac0031b5200d42998025014e154400f804506ee000c2b8836900ae35b40d7817e80af0094001801f008a0ddc2b88369006a015c197830f0a66029c2a881371c3d015e0128045005e0d44a0d800319f100d6012801f008a0ddc0018d30805f009400f804506ee0f0a012c05b00ae0094022802f006a062c3868b2480b7015c298802501c2029c01a80751936117c01f4057804a331402b805b014e126c01284e70a15016e0128075198a029c2a8802f0a66015c012813311ca15d402d883c80eb009453f405ba34e00bc01281331936543c6564057804a04246594035804a000c663402580ae0114017807500f6027c01282770642062c43e8b6f008a09dc1a29524804b015c03a807b005e004404f802500b6029c272825d010a3402012c0a709c200bc02285711a5e00941a38b6f1b0a33dc08f814301f605540a68034813f029c27284e1159a2aec0428aa880f701d429980a70aa200bc02b804500f602c404f827706421c345f6818b107a09a42ba40b180ae01d403d802f008a027c386818b1475027e02b807500f6029c2a8815b066a08f40da407b959a1ebc6b54075814e1394001807500f603f46a880858a8e14cc053855103e901ee02b80031b5101d618a8533014e154402b800300ea03b44678d6c80eb000c6b88ad502ae288a02dc33504f1015e02b8323008a0d1401782770fa201ec05384e700ae01140178011000601d4299805b0c8620240c580af125a1e544478079036d016e02b80a709ce00bc022827700ea08041a2818b00b501ee05384e700ae0114017827704020c8c1a281ab1786062c03a805b0c861e1450093e919a22eb202dd149019a28f43d78b4e80af015c02d807b005e029c27384e1004a0214672950d013e1ebc670409f804a2a3a042c02519e901ee042805b00ae0c542998555008a00bc053801104ba1524351950d00f606540c384b9022605bc120937080f7027c3d7825900f5027e54395411465015e299805b005e0ca404f80b100ae54345cc86a30c7240f40c195210ccd015e05384e10a66015c55d40b1805e029c2728329033e2e643518639207a060c680409f814e139c017805b010a051409983350a6615548a49460810b029c273802f02a604cc05e405b814e02ec27384e100b61384273855101760c542998045005e01d40698195030e02c42a486a30972044c0b7809f26e101d60018da680b715440ba80b5005e01d4a868085068e016a03ac00300ea347205dc0a70176154427084e5018e14cc0228003005e0ca410080d30286027c2ba883d234e24b4a6480af0226058c071854b0266190c3508d450492023c04981c481c7050c29994c90226058c49680af008a00bc0d58201062a000c07693d51ab234f4351808f0b2651740aa80ac81a7000c5b840c789ce13040018d7b15a600bc0908133017235ba05dc00302ea155c01780a709c202ec1a38ac10266016a05dc003010a04cc68e40b5800634d41a38ad28163000c6c3409f800611cc567409b8772136a03dc003167a2cac46e85f480eb1544001830b00ea33e202dc0031546290409b89dd1571011605380450316011404f8551013601ec19a805b08e614cc101405b80b629b204fc05b01c501ee62e805b820601ec407805a80f7016c04f805b00f6011404d805b016200bc06994e3017502c629985550162060204fc33f005e027c069853309ce19740738add152e11a406386bd016904ce0018571049502ee0698acd15961384a868aba816b00bc5508a9f2a1a027a058c30b067e387204fc02f01a6138454d405b808a062c01780d3013e011404d805b01620cc447b802f01a6154429887010536000c512823d017502c602d804503e6026a042c003016a2a8a02dc09f005e034c04280fd00b6011404d853306161a4a02dc00315aa543402d4085808a02140c580b0824314cc492892c816300bc0018571049634da042c103005e034c0018084813f011404d829b000614cc01780d30aa2027c0588a1108f235b2058c0d30aa214cc05841038316011204fc003005e034c2a880450136027c0c580b580064bac688853302ae24b204fc18b154501ee32e89f080b7000c2738ad2808b000c022875d1476011602d801f064a040c022833d013e199427d87a30f52469c8bc889909c2139403d9541263a048409988f5016a321c2bd828d05e102d605a8da4826713ec33287a9113213843d191a722f2139403d9541067a4c74090801f064a33946c1898729563612090c01f064a33846ab81cb1ad101ee00f80031ada361c6a8812711ea0e4cab888bb1b51016e02d809f00f6048405381bf18e204cc6458531123104ce2738c892a1a) (ReplayFast.packedGroup 6 0x12eab7803127da048402580d7102a039a06bc0310096035c076802327da04840c080d30e6e050c8d691a9110203f48b689cf29a604ca025c0d701da008c0c080d3021203fc0738737028646b4344888b29a2456408f895527b201d4057804a81ff060c08480d727da04840c080d30e362ffc44281650f2a021c191852b12aa03f403a854901fe047c100878481ff083c0d39347208d035e011834306b24fb4090818101a6054c36d873b033e039c29f80d70212060c5ff870d0f2a4dbc08f40d7862a310406b80ff11aa1e8c8b591790caa196c70491870b66495434288b883df0c2c05b821883c3429c263901283ab369c9838cf4839f1a243468d8483970cbc1b1828719061fcc2818790809b013446241c98bbe49b2026c99d009a546a0e0d42b03724d920bac4a302e906fe31e86a6836f010c91941b58c121ddc30741b397922b9c5d08589171106be0d78ef31f4e076c7cd41af835e3bb40ee8eea835f078443a41ada0a62eec6258f0c835706ac1ef83dd07963d0a0d5c72507c20f3c88e41a3a70a24fa0bdc23b1a6105162fb90e282630baca8b412f8a8a18fa08ec60d00e64de208dc56110f1040e99683a5230a287a070c2070a1e21ca03ac0e100ea3432070c191020501d6081830f031a2d34199835b0fe645b4081818d169a5244018406785ee4b4a02ec3bb0bd61692018c031147606340a24031828a064402e8145153a0c2c0188acf0ac6019c56594e303661444561812d12362aea033c14502362b3439f811b159a00c456786f5153a0ccc02e814500ce2a3c36c8ac300ea08a455d8bb10cfa03849928a5c81c30a1c0f78539040a0d8a03ac11b159a01740188acf00ce2a3c54e86d91586158c199812d02ba05ec4e484dd0f45019e08d8acd00ce563455d406780622b3c02e852b0f2a45b4995878280bb01d40338acf00ba2b2c38c8a8f01a651140704067828a0644018ca9d006205140c88a9d0ace151439a88cd14da160423480670de22972033c1450e6a159c0198067156500c60188acc80bb034c0a29345159a017408dc0311539038640a8a6c80f71aaca8d4075953a01760c88144806314fc18e88c306660d846c0835d0fe61fd42d9916d111e469c9ec9485006201d456785630e3e4d5c3c18e210bba19c430a805d020202643b1407586660c7403d83610fea469c3f9916d00ea14fc0a288c301c22b0c2ae91bf23be05ec547811b11e6359456540e1863a0d843fa853f1b0219f40a28729157635943748aca80f70d6403a8701028a46a455d807b159e159c9998a8f06c6277c3fa8729125101d60a28075159e1ce4565853f0e7a2a744898333063a230c6b2836115761fcc3fa872922da469c56194350aba1aea03ac53f063a1c040a288c3068201d43a28a9d00f62aec8d480d306c20d743f987f5023a45b444791a7151e1e0c710935727b252140978131058e085404c8615006209440ff407b953a0d042b18145118615040708ac30346034c7dd871f26ae1b2c03d820f1f761c7c2ee853f063a1bcc96e836106ba1a3c3fa8615116a469c115885b27b2122431784150f8901ee03d8a5c8347051454e80e115865504547811d269901d638d8acd0a7e0c740a287491596068c55d80e115862d2c40295410cfa01d44be8a8e83470c748d492ff01a622048bc888f06e64bd4547419f833e02140a1874101d9067e0cf8d2d0e7e34ba0cfc7450e8636920ced54907b20f3c85b41998e0e0f3c1f090bc832b11f405e411d851a1fcc08e87f48307060c0a2418f8b164e820c4d16b024105460b3851d0a4605a40a8801683070dbc0114181803e05120bfc2df0416005a0bbc4a5035a2b6c09d417587ae1ffc8b1814082df1be4a2c821f10d5034e0b780d3164905be03a8c9b06660c3c8b98a7e80eb064403a4003800613f20b2c00307a9056e001845a8047000c01141578006200a0aac00323d5054e0018a02828b000c5634143800636720a0c00309e504ee00184f4826f000c27c413380063632090c00316cd047e0018c2a8213000c64041038006358207ec0031af903ee0018cec81db000c6cd40e78006367a071c0031a9503861a085630e521e8c2dd817a81a7000c0c68cbc819f258426681dd019b408c26390de80d301a4a3740c78c8a512a05ec5450e7e160205dc6fd0dfe007205ac0b50c0a02c405d8a4b11e61ce454781c903220a0483c40bb816229b205ac5f90c0a17fc0588739115a02d405e9345004a37ec4528283019607041fa93e7120603a47b08f93017502f605a860501621ce445680bd018e2b8c06789290ca2063c1408c5d019a514c5cd40cd81b615644b388230faa095c5cf40c7818e02d4058819118b9031e05e80b50c0a02c445680c701ae03a40668bb3173e11b40ea40cd839249cc7ce40c781621ce457281c901d21f9c7d540bd915a02d44798cd319ee33845ca831d0ca2063c4578b32817702dc05c8b78816b02c4abd80b10c0a0d6414087391f6e06343f340b18e72029a012c5450049029e1a992d2813f0bac94b408780062ef2042c0031a4901ee2ad83350dea14fc5da916d111e1e0c71093fb26ae132c46b4075800632f202dc05b10e243ba02dc67d0dbe21c4878405788664b1a022c0f11f5900fe85590a507ae000c85590a51fba1ffc2518508806b000c0c4402f8696496c9f2402981e2)) (q (ReplayFast.packedGroup 6 0x15fc0fc818b042508568c38e09283a189a109cf470302449a106c18b03063c62105c0f12189081e2558ec6840b4bb407e4203903603f2059c0b30992131481541ff83fe13242628f8c83ff3f342638f8e83fb3cfc0c18f4683f73d5c0d28f3e83f33d5c0c48f4683ef3f1436f8fc283eb3de40d28f7a83e7546ca0087d283ab08fc09541d183aa07443618cf883e307c478e818b217507c60c381911e3507be2b28ad683bf003c16484be83a31b240ea41458b3e131c0a241cf841a3fdc2244061a4ea4a3c6ff86d68053414c03080291f2903461a580d0839b47dc43941cb8b86402a0b3c16902ce164a0e4c043010d07060e08187030644320e0d10302aa4482032c54100c906d6192824683570f142f84141878a050209bc3c5026d069e1e2838e81eb0f6407a41a587ae03d20d1c47701e9067623880f4833313bc07a4193870e03d20c8c3df01e9063627480f483170f3c07a4189879a03d20c3c3cb01e9060e1e380f483030f8407a417d87ba03d20bcc3250381017603d805c80bf017c0e441218242101a0b8c12128b105ae9a2818082cb14fc11540eb85da03aa06dc0f5033a211c0cc407b8006240417c82eb04e2169439c807b0ad605940b581710bce48fc3348c6d0c3e036a0b8c0030e721bb20b5c0030b4a1ce42b5850f13621354039927f016a1bb20b2c00312020be42d287390ad61504482848d034505561e980f481c31194282846080df489c246806e80f7000c2b587390dda02d4070873900f61bb405a85a50bce240417582f5260a182c1968ae304e211a49a284810a86497c20881130efe076437685fb0dd248fc00e867d056a12cc309861f089602bc0ae84db0f6e5194107816529460552010cf9f00423f120aac0e903be05547cf416580621f9c2b089e682ab3ee47ca8f8b0b7a243c3d687b10cda217c007863321e901ee48082f905d60bd413885a50e721dfc2b5891502aa01ec2a188ad0b02497c07a81650dda17ec15b801d03ce047c9c2819d09a2058a0b2c73912020bd417585a50dda02d42f3860b0d520afa03dc9150e7209c448082f505d601ec0aac2810dda079415b407b92020bac17a82b700f6240417582f50b4a1ce496282d70dda02d42f3860b03ce03d40ce92b902c504fe003835f26b624a206fc48d1386489c09f80de82a71344269843a828715040014045a152011478b4115a59e04547788f62809318440248a3c826706d407cc0f9080203d2090c5450301047e000865f257e108c56b4117875e03d2008c0111585045607880ef1dc904261ff81ab01e904161ed80f481ff0e1407ac0fb01ea340207ec0b92b1103ee0c8800281eb039c5a380ed819200c2073c18d0005038e07191430dc2451a071c6e30dbe451206dc6e9116e1bb206bc34b00a60346a6a80f28157143ca964087874e569c1d2408586a64d02025c0d9006100d629591c10539008e06981cf1b4a1a446c1402185923e2a00fc0ab060d000e01880d70006008c00f836f01b600d200fc0230006012c07d87370e66007c04280ed01a60cbc1b1830b0fe6523c29a807501fa039c07f811f065246c433e8179130a044c0d28021015e503c0e6899104920e4c08481f701c6121419b84711cfd008606b802300061cdc042804b01f6007c0698733065e523c03a80ff023e46c433e8985034a0c2c0bc81170652039c076853501fa0d8c3fc87870fea469c3f982870df605c40e584ff03ee092406180c100423a1c0c9835505720c1c7ff92cb01a216c407a908304ea076c043402180ea047c8d8869b0cfa0ca44ca8701009603ec0a986170b0a16dc431885f080640340ec82811f2e2c1401081330ba61b24339882e81ff039c02580fb0046000c39980ed0e6e007c069853501fa0214197948f00ea035c1b187f5234e1fcc3ef830b050e1c040a9820f016e07bc141827f039605ac0fe81fb022e045407f8213130a1a2c340862d10b61d4c45a86c703a20b3207fc1d9041e3dcc0c9946505fe1b9c8708f892105039e02580fb0046000c39980ed0e6e007c069853501fa0214197948f00ea035c1b187f50f92469c18587010df61894384870f0c86055413f80b706a6072c0b5821d03ee044c15194171eea3a3c9278307030e247206bc003009603ec06b8085065e00c401180db006a1c0400f80d306160d8c3fa948f234e1f2403a80e70c4a055405b935302d60a8c10e40e781ae00c400180db006a007c04280d3009603ec197948f00ea152c076853501fa0d8c3fa91a70fe60c2c1438e5d215a1e44121811f016e084c0b58985208e044c33e92090975036e00f80230e66050c02580fb010a0cbc069828706c6472c05f87f50a7e523c07e8625190601d42a3810481af00c4001885d028614fc18e86f3009603ec011873b01da007c0698287235a1a24443888b111a1f6c8ac9349034a062c090833926de4f643f7811f015e07dc9304003809603ec073800302664bdc44d87fd01ae0d8c04240d781ce000c099818b009603ecaa081208007000c084804b01f6039c19d80310046035c06d81210ac62824042817d26161e8c36291a7033e1c34a0e811e81b7062c042801f01a60d8c3fa91a718de14ac07e40d78062000c08480d101b253fc09040038006036c018400381ce000c06b818b0311035e00180e70062007c04280d306160f22001c24d0005) (q (ReplayFast.packedGroup 6 0x372103c3f907ee024c04e4205856203f4149829f017e45fc1394203817e08ec21a9559021107760098999062e24f20dcc0fd003e01844b487790272005c0dc809b133106e607e801f00c21de400b80fb05620a4c14f80bf0e921bec091851f018a0bbca82932c824703f41588119823206e2030c1230512195c15e8647081201820dcc0bf056204e400b84d7076a06a403f932d01f1046614981692365007e15880fd05260a7c05f80fb0b8e1c243a486fb023248ac32792210d6a1de41928493061605740a482b7037224f400b9203030a007a08cc0fb056203f4149829f017e1c243a486fb01bd03f603a8031006a1894063c0fd102e20748b6879f018d014603a846d006100d6018803503ba039c07d862500a22d145a982052a1d014601a80e701f618941618b41040601d201ac0e701f62d0410381dd017e039c3128035147a29041618a3f0d7a129c5ac811904ba28bc44e8a30806b081c1498035017e03ec15882f70b7e0c44189827d07660ed4921809d09b2014429482ef05f20c0c8e88e5b0e3a08e413993c90b0e496465f405182ba039c205842d0f4204e40288ee32446568a189c2b109a90c46158815f077e135a17bc207056200d40ee80e716e21bec9e082b101f210fc1cb843b02a236aa103c2b1006a02fc029807f0352098c21d80f883530ac49e0412985ee057c084407f856204a411d403583ba02fc07380fb0c4a0ac428f85210a4612342498b59035201fc9cb80350586190c18a403596de2d64a7884a7006a02bc08982ef257e081c15e8199164d06a6073848d16b2077405f80fb0c4a0ac418881a916e20b0c5a0831304060c645a842038172080a18cc539094e225401a835d02262c7c484845c862728f451f84a7006a09740898a2f121228c2101c7b529e21e6c1018a3e8353192c1618b7080ff02ac249848d0a3e02fc073862500fe0ecc4cc81bf245606a41df83e700b60bbc1f88b72835303ec05580bf092606fc3a4848d133248ac26880e70c4a0ac40b181130626016c65f886505a209fc5d48b3280ff125424980ab03ba02fc07380fb2ab20fe4084843f072e01fc0a4814b027206a43218999127a1d2418bc36d01d106a62468b590156147c0d482c3062b29045a28b03042247920d4c7490ae606a430e952b030a02b203fd55901ce12345ac8493017e03ec312816311be044c4cc81bf29520c4c03f9337147d0c4e2538b7280ff14e499b8b4300fe456c580431193f648a414a829e83bb03ec0738b41017e039c5b6830f185e03269cb8b32817f039c15880bd017e2dbc05f8031056202f407d80c91a5d02fe018862503ba02fc57d8e08817f077403d80fb0c4a34c419980be83bb01ec0738b7101f6039c5a086250eb506be24682f081e306b40d780ef01e23b9c76f81dd1dc10c3608480f90df20ac446f8397076a06fc901848686170ac484d4301932608ea051c0cb01464592148c2b1095502a60548187052102a6868818321b9000e054800285ff232c001424f849e000a097c12f0005029e0538002845308a400142fd9c66000a0e4c1c900050beea9d800280c3018400141cd839a000a17bc44d00050196032800285e34a4400141ef83de000a0f9c1f300050bbe36b800285db4a3c00142e7914e000a055c0ab0005021e0438002809b0134001405d80ba000a172c8d9000506560ca800280cf019c00140b5816a000a05ec0bd000502c60588002804b009400142e38f3a000a16fc8ad00050b5e450800285ab232400142d390e6000a167c91b00050b364308002859723cc00142c7920a000a161c8a500050b06a8d8002857f48b400142bbab52000a15cd1f700050ad690880028567133c00142b18aca000a157c56700050aae39a8002855315a400142a788fa000a152c73f00050a8e39c8002853f1604001429d8afe000a14cc57900050a5e2bb8002852b151400142938a86000a148c155219d0a36001857f03f50216042800280df000c2b2806e850f162c1d4406980d2476a142c06d098504161fe810484fb16fc0e9427b931633bc6e641f983f2000a13cc8a3000508ee307823b0c0d09de2e086e8841b09dc10690b684ef083407a8f1a80e301c43d040a981520284267419d833a22f2138c7e7006109bea4780748047193c011826e84930924018426fa25606248a14269836e4c020fdc1fb030203d488a42658322061c0aa8f3484c7098c75f81811b8d098e0c8817d1b95040e021810283db40bc264912c820f041c11d81ec84bb0cbc6b240dd81ba299a12cc28103c10956307823b2015093e2a1927a814f179c305915710ee029a124c1a300e908ee11d82490b86180c2c5824f2502095212bd08d2216017c7e44255a1a203d4795424f8476170c301824f03d208f2127d0b9030642ea124c603090a15fc30182490b86093a128c0d916b1093e86d824b81ea3cca0fec1fd031603d488242498c06170c300858b071a4a04121d0a50306429a120d1db0f42112a0efc5e303bd08f611e8f37031643fa11ec0f503063d02053c8c9014e497a11dc60304570674018421b8d0e12b42c5821b002610d2114c0f9088e1b5c30d857283770ccc18781ba843b3ff477d81db201106eea6f81ba803f007c29441d183a224ca10dc58d073a103a10cc2192222064479f421982aa03d47a74213a03605f480c41f98212) (ReplayFast.packedGroup 6 0x9c16490d8804f018c7ed904f032e04040368095007a3dbc01392530f1e1e4c3ab87bd01323ee4aa192d1049a435c2ef81d6806b55641df8039034a05540b084c105c600d201cd559000a057c0b080e709820fb404783eb001a017c01c8fe31fce105c0308f8500ca011401f820f1fca16bc20b82311fb24adc01d880b080632c480640659ece03bc018406180d20ad403a405faab20fb486983eb001a43542d584c100be1b8486c405f826e20b442b81ab0bb641ea022c0c5019602941764039894605d401c814110521b3c3c581a70b5216f42da903520c2498c14d81c4806b43cc7f5817521b500ae01a817d005500d601a818702aa440201ac05f220d00160af84db01260114002829d077e00d486d405b816e3002022c15f09b6024c044808d02be10d41678286800b00340028159035100d60d290f2800b00140498480800b00c40b08093011a021c0d7807501261044041808d03b200340d1803503d2079c82981972172064c022820f048a243c3eb84670826028c3d6809702563ef47f1815f000a4082022c0930822068c01a81e901962e8a01ac093011200d420880830346011493f802a808b024c2088083034600d40449107030649fc88e40358126068c2088083001a00d420980b903e900d604981a30822020c0ec803520a6016c022405f8306447202dc411034a049489890991fa2032c02f820f0f7101168859109220e095c887866d0dc206c201ac0930346104404181e304da094c63880ff217100ae0c481a521fd00862f4823a8033089cabc801f01ce089c9cb87790026003415884db09aa4974096815f029202ac249802100320fbc055874902e21c2c291802b06ae0a0433580e90f9e50a4075895311de056401a402b87de09d430784a1026600ac17a825f056e05e449e92c4805705c43e78273055a476c9b240198e9205c4385827f0506079400c82b705ea00c40158651008a016c5a08b71061e0f2202dd4b112d634c2022cafd296230d2015c6230056254c115402b8c4609cc4a98ce3260208f2010c00d003e0ac426a80ab0e9205c438584930a46148428784db0292057c92e80e7044e4e5c3bc801300c200840ec806500b617f44a983050c4607ac156830704ce429c854804508a63e0c7d88fb51dde00ac040406586ae07ac156830702fe254c0e780da8043183c250813324ea006415b82f504d603a4010406182e21c2c4c185a700ee06d400b8133018223fa022c2ad060e099c022405b84aa07ac13692bf048200d6124823c803f039c1138013001a0ac416184db09aa057c0a484930d6a0af401a860f257e007a01ac2b109aa0fe4962897f23b651cc010c0450061007e0f2820c803714e411284a880270ac4009801b091a0bc400f839b00424aac16340218582123417885cd003e04a41d980bb076a0f9c1cd80e705620b3c09c816909561e840528046803f123417882c100360ac4029807f0392019409482630016002424f84aa80370ac400d957300a6037a00dc2b100270574913400d856202fc07e801f001a1234a33906f0582014c03f843b02c2098a006c0310036004c07e800d0c7a18dc15880bf0042173c84d8952804300d42b080d90036004c07e800d0586007c05f80e701f604b40af8149029600840fb81bb1a59008631e86370c861be414982b10f42338c0a885290926254c14181c316ee06ec5cf401b802603f400686430586007c01a80bf01ce03ec9cb8301257204b40af801b0062036411581f7047a338c996401b806208242b081bb033a02dc6014013856203f4149829f001a1c3c009801b020602a4009801f056203f4149829f001a1c3c00d810302be4e5c01a80bf01ce01b494080ad00b60bbc8ed8cf50d2e008200dc013001a1be407e810901f2098c9968153036d004e00686f901fa004cabe810901f20c340df83b5072e480c0a9401381fa003437c82b102c2057c04788df037e124c4f98118801b004c07d80fd001a19042df85c901f205840af858b09824a04aca8283007d004e07d80fd001a190400f85cb0b7e172407c8161057a006c05f803507ee07044f491951355003607e80fb05620a4c14f80bf0e92004c03087270136030c006925d09b60bbc0af839703960422006c0e719c603f4004800d001618ec05f85eb086a19a42c98397029e04ca04dc0fd05621bec00f809b0b0e124c1168118813703f415882930df6039c92e84d509b6257424981dd0271018607e80fb05620a4c14f80bf0e92004c37d801f01ce0214a9580e905ea053433d8999015a2574030893d0272026a056c0fd0562147c214925d278217a407c4061802603f406180fb05620a4c14f80bf0e92039c04280e905de010c023c1150061004e0098647239a011c07e82b105260a7c05680fb017e1d24073808504fe0182056c0410ef648241144061831e041c04e89430b2206ca023c0fb056203f4149829f017e1d2437d840912ba0b4430e832b031e011c09181c7167e0d4c0c2827f00c204e400b84db02c654149404061831e13040569201020e027401f401381f60ac407e8293053e02fc3a486fb003e039c3bc896900c2048c0dc801303ba063c8e6820301ba219407440dd8c8e18748e6818f0a3e03ec15880fd05260a7c05f8749113a007c01a80ad2402081413f820709a254ac5d482f505d6525c0498fad008a)))) (q (q (ReplayFast.packedGroup 6 0xa0c14e829702ba503c374936505e601f200ac007002a001407d80a306bd007607d80d91681005608482a703f1001e14981d9000e0a9c0238015003a00a401c80fb01ce02742f5806d00b21124122813100e200da02cc007054e011c0ec8015003a00a401c809d01be0edc1cb922f0766039c1c9803101e2425c24c80590875027607d800700520e540ec8039002a007402382a701b601b2014c1d9000e005400e8047054e0acc15a8519081600a42f580f905ce16441b78281013a05840428643046e483c3a486eb19320adc14785928053001c00a81d9003a0a9c014409d86de0a0a014c0f9000a514200ec5e907ca0acc15a840912ea027200ac01d008e005407d802880db07641418efe805307641418590803b03ec00a804703b20a0c1df8b76802b011c00382a70526037403685e91332452c4ba801d054e0afc17683bf0182030c00a83b5002e00a41b78b76805304bc29381d90e922ddc11a828119e61f8200ac5c105fe0a9c1df820f0526076430c811d027e0a9c9bc841102c6005414d80290061024e1408353006d01b606e80c10186011c00382a703b2024c036801701f6058400280e7050a0fec2c8803704720bd40ac83b081270374049800681bf09ec20c8e8480b30a6402c40dd83b200e4023800707ca3c2a06dc293003a2664ac3404783b2001c06d8046819f0a4c06740db854e0a4c2f483e50b8a0074067c409229637fc1774047800e0a9c0ec804700da0f9c02080050ee2162c0e1808701b5011e07d8001000e0a9c14981d901f20e541cb879924ea36d4695881126a20c94111897f24f64cbc4b9801d076e2304140825f008d021e11982310569020e00e898d0385001e0ec80071fb6020a003c081000e021c00280838102001c04140879a8e3ebc07d835f010e033c26481a503023cf2003c08129d217a400380350475001e04081d9276e001a040c1d9248a076401c80df01d617ac946927f01ba002407780f51b6203f41d491850f12076401c81ad24fe01cc946817d032202048e28f0f043a1b7c03d82c9272e33d207ec2b1073a210c24680bb087903d62e892bf1022210a077d28d0562076401c80ef1b6a047a075c0ef01d6108c06f81d900020aec2e8804f0f32070c4c6801d01ea0ac40f789c3245d03d607d891703b20a0401b85ad05f20a5c0ec8423095a12ac8a940eb81be076414980eb01de1744027879903864afc40888f512fe4cbc14f836f26460a04042874881df076401c8f0a81d7076401c8e3d1e15037e0ec80391a5503762e4858680bf0fe402f4093854e03e2044c4c901110186075809301f600141af80df08d2037406d803900c103ae06f846900c5037e06f90a907d603ec0af8005004d037e06e80fb000a0d7c06f8d4701d642f4263815f203503ae0028d4703120a7485f40df81f600141af80dd02be4314264821281bb03ec06e815f0982459c0f040dd800a0d7a06dc0f902c2250c85290ab02ae3f72067c21d09923d5485081db20cd033607d8749248e1c2ca0740cb861e4a1c3e38b70818b095416a40b78b1e55fa056c2b101bd0126335804910fe3f02055c29d03f653a40fe4035800a02ac0ec828d0dca00d495c81fc81570a74374400785da0afc00394e925720882026c12f021646c2014c029009a4364264901c815310ec1d540a5861e5102051c15f019d021e04381810439026e084815f019a05f40594099853210f204bc18703223ca2047c31d01b214dc3798341289a45ac5c287a30cb2194c8d391790b061c0c341821480c703ec031822b02be0014059835e811b175c2f9880d001d021e77c81a51df5020e14680f8809b4adc8f0898e806f0a0c2f082808017002c01b829d009901be6d181f2809b062c8944037853a3d6a005c00b006e055407a8f4a806f0a7400580f51eb5002e0058037011a01bc0268083107e42741498191225e108c87a80871f5e04fc2649034810f178c74384c1056214a426890350592003c3dd921710664e542cd8ff309664502041c04d001600dc0468e8729d21edc95c8009260208840f7404d806e444c2f492b9205253a4260806f211e08ec36d90f5009a182c0ec81df0ce2445c3729118809b171496d905d0ce2076c0ef400b806e02340378e87001612040c891088017234c1588083010e002c0048435093e162c1d184ab009902367658ea50b86074a037c0371e763d442e194e90f6e002403783a8806f3a1c2f781811e76373c0be8f4b006e3d642598ef5011e0a4c21190f51e22023426082b1023e14a42d084d112463bf2047c5cd0bb20e9c005800911a6127c1484037a1ea05f47a58dcf0bde3a1c33880370526108c788808d09820ac408f85290b4213440448efc811b04fc7d784c91df900de3718dcf0bde3a1c32f8f031162126c2d080371dea234c158808281131b7403b408384362c3a040c081226606047a6408182fa06447aa407f80fe06440c5912480ff3d1c0c38f4e80ef19c40ef40698ac2045c433944280cb0a546364063800a351a013c1e106bd001e02f802700be001c0af822b016501860af81e080bf099411e40458c1e0b94141404380d6210404a403fa01e131c84a403d81f60d7a01dd275258a0304127400582be001401384db0073010c03683e7012900d63078277165d009e002815f02c2039c2609559007200d47f0901d20f6) (q (ReplayFast.packedGroup 6 0x2dc45a0802116de008c68a8b3280470aa400f8b41055e2dc419a802116de14fc8ad8afd08ae2c5428e851b0a1a145c8cb80d323522d640b2872280430aa400f82a502d6034c010852b2b1a2d62010c01f05522d0415791a70045007e15882af003e0d7c01880a51a61007e01882b106be0d04154850d0a2e008400e944b2aba1e8c696801f1a2e05940cf958d1a5d007e158835f05520074aae8d2d011e007c69740238fea032a010c0d90a9e282200fc16b01a614ac03c8794803746fc3d3876d01c2194416a4019800201d200ac88f066a157c390819b125d003e14e815f0011001e153800680172ccc1658b7080070c3c00140098012409c002803d1a8e131c0f64009801201fc10c8015001644d40c88f56801706040be8f4e801300240fd90270036132401e82b109b6136491384930576193402b800b001e176404080191eae3c542d586e1011900660c090691efe428c2db82170059003e00d84c903f6038c007801880373d7c0c09144803300640c08f5d1e0e3bdc15081768033450c8348f7f1fea085c0bb400f961e02040078181214601dc8a1400f9eae3d740448f14801300241d681fd204e131c01e82fb04d1002600484db01f607b41af4009801e002442c400f8032092c0074019a602170c15c926f0862006417d81ed027d006693793010846213402992af29d207bc6ea8030801f12040fe80210db64abc7e590271e7e3ab4029829329d2424426082b10442426c294911b0002122400782c903be1eec3de8671242e1f9416d93bf0276015400d40158f6e53a400482cd2601004637c864d0e220bf421186750b9a14a425587e8800f001c0ec8001016e3c2a003c0010b1e076409983970b3a165c93a879900220a049a8881104460484997800722fe0b9a008c00103b202dc69540078b1e0a4c04388111c7a08bc3cc84490a4e2e4a001c31d1a5d000600381d9002a008c15380e700020fdc02f80cf0b8a4b7c4ba80030032021c838826c8003008c1538015000e07642e8804f0f3249d4015814d003e036c00881090116059c47381d924ea1e6400c80012322018413085ec803303ec0ec828100c1004600a81d924ea00ac0278029000e03ec01182a7002a1744000804f03b249d41c9802b003e036c3cc85f90032009c2f383f3022a004487190e908a243da013c35f0bce0764157907501260be404f81e1128a02a200fc02b00460e4c00a81d924ea1e6402785d105260a9c073800101f6001c2158811005e0184084802705f200a41ab82af05be007c294835f093204340f0402985b204f40a3893c804f008c153800703b200542e8881100c204243cc80291282009a014c2af05be553a013c02f03b2008c1538007002a174440880fb00c2042493a802b029a0e4c02780e7004e19ac09c808306be17e4853804900521314aaa84e31f6a082c546402f802a07642e8881100460a9c003802f00c20422017c01503b249d4015814d009e008c15380fb000e0fcc013813904da0d7c25086db214e00a40ad90b2804f136c013402b80460e4c00a81d924ea1e6402785d1054e039c07d8007212e03a4100802b021200bc01d80e5235e00cca39803504ce020c46f8026806b058c72d81d4806708041498449036a149c12f823f1b4500be01182a701ce03a400a81d924ea00ac003810901f638f44cc800d0c86179c2fc835f239245fc3b0402b8526008c15380e7002a076404594fb0f42112471e806080470054000800703b2008c611802b0f3249d4073909701d203cc0fc92bf0f32039c0938c230c1e17940378162805700d402f4023802a001c0ec8023005e017c015803f014e183c96f83c104da15ec4ab402f8046005407d800703b217440278799257e49d447a802f00660734307801303f20d7c0af80370342096201bc0fb03b2024c030403383b21e6493a8325257e03ec3a48c8700c60bd408480a7006e07c2017d2bf03b21e6414980fb053e0b349f1835f0c1e026a011c015000e076401185d1009e1e6495f9275086610c4192829d006600bc041891f0c1e17b2017c0e701f60764053866b03f2035c017403381f6019c123895f0501008e00381d9004600cc01ac29d03f900ce07380fb005f001402180388047001c01f801501f6076401a80a7020a01040b08095005e01ac4de829d05064aa401986ef0976008a01fc0fb03b20a041214035869600dc1364003800645da00ac015000e03ec002835f02be0512014cf1b098a3c8a00ac48b000e00d413c80150052076402284a116ee017c0ec829301ce03ec1408283010a08043a486f923620134066801901a202bc215835f008e258414c8979007e016419682110f9e06f4714403f81f60d7c0e8803f098e076c7a2405981f60d7c0ec8281010a1d24141820100b207fc12f87cf1c521314712405981f60d7c05980e700b206f40088c830a72094202cc4532059011e07d81d905060a0404287492362033406086430526039c8d7803705f20a640b74045802a001c014805f0b8600d42fc80bb12ea07641cb827901ce03ec5bb8e2d05020a0c4c680db04c24eb49188099021e044424c4035800e00a404b8b8a8053005407d8007005201141af81d9054e00d43074045802a0a9c0038029098202aa014c0fb0052136c01cc14506bd00a615381d90862108c219860f01f60a4c7168b77008a) (ReplayFast.packedGroup 5 0x10142b08029002a006c17084a3093a22aa002c01d004603ec00f82a7006a00cc01e80ad000a003468b80070a7200a45cf80110a5600b460080d3015e1de40489505002d00a600087950f3e45b4446802925f634c41558d2e805b012c00893d9125a05b46008d2f01a6044c16181351a6205ec8b54003806e00b41848065000500de19683410e5634c201ac0010096007caae8d31055634bc01384e31a2d008e00080fb004600be0c6803c8047014c0118481005e02b468b402f83320002011c01d0002004c0cc8d168033012c2b0802f00460b7441187ab00310086009801d8db600060738000801f14f400586f3003a1e543cd879f0fd6206c4468489083e461c1c1867d0041002614e82a705260024062800e80671bec37c8748803f007c173403181aa00c2017c8af006100b65c28030805351340184025aa1e00c2011c46300610076ab080308037530c0184019a89600c200ad3d5006100469b78030801702e40184009803e0a7a000c01b003a00c4076800b04de00c400080ed15fa002c9fa87f5234e50740048b6e80170cd4197800a801300c400080ed15fa00440118b71058a2d62000c03100020ccc1378001002a0a74004812d0666046a00ac01500620a4c1698032802b00c4199826e80030d640008b7100f60d7c16582a3002a002416f83bd00ba045c7e780b104e1005601882cb16660cbc1374001803e0c3c000801516de02f41728025006a120200ac53f05d24b72000c0310abe0cd4107829d054a2dbc22b8b151822194400080d323522d6400a8b330882096ca47801915c9005601883351f760a2c29f86f506c632bc36687f3291e1d6c2d98014800308045b78359288a2ccc49a92f706be02fc3bf8779005a01d45448001002e23ec572401d80360c3c017401b81f634b400d803100ea14f405c8b4100a200740148d3106822e1406a800302d6034a014c031080a158403d82cb06be334ca2180690f4e02d407b401b80622d046968293003a00a469882a300f60b4c16582df06be11a400d8cd2805300c44d18b41289a45ac98587a30ca619648d39179005234bc0b582e50046034c02d81731a2d00d62fc86ec8057031c0184011803e01ec16b80bd054a0a5434a8195001200ac008815f03f9006e08b801a805300c48c38671005100ce199944b22da1fcc065402f806246545b6402d98b600c2007c00f00570024039927f05a9003e00781f8802f005c49e80a1049d002600f82e7001100a6ab08214804f0a9c35e4023854a5632010c1430969007e07d8023061e008400f82b106be0aa41578b6d1a162dc2011c2a9003e2d02010c031003e0ac41af82a9055e))) (q (ReplayFast.packedGroup 2 0x2c0018b7117a2032a005c33500062dc2003c01d01f600040018b711682004c1618b5916de09748d48b33113a034a002c001000a008401740058002000c073819916b1000e07680fb000a014403a802b003218943288003005618942028561000e345c0078d2f043e0aac0698d31068200c2003c00b0a7a) (q (ReplayFast.packedGroup 1 0xc0058005054e0b0c38d800716de0d7c01384e316b1001600e800b00120012005c00316e2000407d800300161b1436180c906bd002e00180fb1682) (ReplayFast.packedGroup 0 0x7380fb00062d04000807528da0092000c0fb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34646 : (runProg 6 (evenMask 217) (s34646,get4 s34646 0) p34646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R (R Z7321 u28 28) u83 83) u92 92),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R (R Z5460 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2669,(R (R Z6128 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z164,Z3873,(R (R (R Z7582 u28 28) u83 83) u92 92),Z164⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4835 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5577 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2950,(R (R Z6504 u28 28) u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u1 Z408 1),Z4246,Z7735,(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5220,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R (R Z6795 u28 28) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4499 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5325,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u108 108),Z5846,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3375,Z7039,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R Z7345 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),Z4724,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,Z5493,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R (R Z6250 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3963,(R (R Z7621 u83 83) u123 123),(R u65 Z221 65)⟩,⟨Z1317,(R Z4857 u72 72),Z1317,Z1317⟩,⟨(R u44 Z2150 44),Z5607,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2983,Z6540,Z2983,Z2983⟩⟩,⟨⟨Z495,Z4319,Z7773,Z495⟩,⟨(R u93 Z1528 93),Z5241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z6826 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,Z5370,Z1758,Z1758⟩,⟨(R u113 Z2517 113),Z5867,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7097 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7498 u83 83),(R u65 Z64 65)⟩,⟨Z1142,(R Z4783 u72 72),Z1142,Z1142⟩,⟨Z1970,Z5516,Z1970,Z1970⟩,⟨Z2779,Z6392,Z2779,Z2779⟩⟩,⟨⟨Z283,(R Z4032 u72 72),(R Z7662 u24 24),Z283⟩,⟨(R Z1359 u92 92),(R Z4888 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨Z3000,Z6612,Z3000,Z3000⟩⟩,⟨⟨(R u76 Z543 76),Z4378,Z7834,(R u76 Z543 76)⟩,⟨(R u29 Z1569 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z5771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3303,Z6848,Z3303,Z3303⟩⟩,⟨⟨Z931,Z4584,Z931,Z931⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R (R Z7124 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7552,(R u1 Z101 1)⟩,⟨Z1183,(R Z4811 u72 72),Z1183,Z1183⟩,⟨(R u39 Z2000 39),(R (R Z5547 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2828,(R Z6456 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z343,Z4203,(R (R Z7700 u28 28) u92 92),Z343⟩,⟨(R u29 Z1472 29),Z5201,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2243 44),(R (R Z5676 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3060 44),(R Z6718 u83 83),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4442,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5299 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5807 u56 56) u120 120),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3324,(R Z6889 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨(R u44 Z1838 44),Z5442,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2589 49),(R (R Z6060 u28 28) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3574,(R (R Z7238 u28 28) u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7326 u83 83),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5469 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u120 120),Z6138,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3877,(R (R (R (R Z7586 u28 28) u83 83) u92 92) u123 123),(R u76 Z175 76)⟩,⟨(R u29 Z1266 29),(R Z4839 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R (R Z5581 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2959,(R (R Z6516 u28 28) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z441 65),Z4251,Z7743,(R u65 Z441 65)⟩,⟨Z1500,Z5224,Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z5718,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3195,(R (R Z6806 u24 24) u83 83),Z3195,Z3195⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨Z1733,Z5337,Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z5851,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7055 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,Z7357,(R u1 Z36 1)⟩,⟨Z1127,Z4732,Z1127,Z1127⟩,⟨Z1956,Z5498,Z1956,Z1956⟩,⟨Z2752,(R Z6286 u123 123),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),(R Z3995 u72 72),(R (R (R Z7635 u24 24) u28 28) u92 92),(R u65 Z233 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z4864 u56 56) u72 72) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2161,Z5618,Z2161,Z2161⟩,⟨Z2987,Z6560,Z2987,Z2987⟩⟩,⟨⟨Z505,Z4335,(R Z7790 u64 64),Z505⟩,⟨(R u93 Z1535 93),Z5246,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u123 123),(R (R Z6830 u28 28) u92 92),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z906,(R (R Z4540 u56 56) u120 120),Z906,Z906⟩,⟨Z1762,Z5379,Z1762,Z1762⟩,⟨Z2522,(R (R Z5871 u56 56) u120 120),Z2522,Z2522⟩,⟨Z3465,(R (R Z7105 u83 83) u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R Z7506 u24 24),(R u65 Z68 65)⟩,⟨Z1146,(R Z4794 u72 72),Z1146,Z1146⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨(R Z2783 u120 120),(R (R (R Z6406 u28 28) u83 83) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4036 u56 56) u72 72) u120 120),(R (R Z7681 u24 24) u64 64),(R Z296 u72 72)⟩,⟨Z1380,(R Z4895 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z5650,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3009,Z6655,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z547 76),Z4402,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1583 93),Z5279,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z5777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3312 u120 120),Z6857,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z941,Z4602,Z941,Z941⟩,⟨Z1821,Z5415,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6000,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨(R Z1195 u83 83),(R Z4817 u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2030,(R (R Z5555 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6472 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4219,(R (R (R Z7710 u28 28) u92 92) u123 123),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5207,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 Z2250 44),Z5693,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z6730 u64 64),(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4454 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),Z5304,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2412 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3331,(R (R (R Z6971 u24 24) u28 28) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z1034,Z4663,Z1034,Z1034⟩,⟨Z1850,Z5447,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,(R (R (R Z7246 u28 28) u92 92) u123 123),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7331 u64 64) u83 83),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z4710 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R Z2680 u120 120),(R Z6188 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z183,Z3881,(R (R Z7596 u64 64) u83 83),Z183⟩,⟨(R u93 Z1287 93),(R Z4846 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5593,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R (R Z6524 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4270,(R Z7747 u64 64),Z455⟩,⟨(R u29 Z1504 29),Z5229,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z5724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,(R Z6813 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4519,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,Z5356,Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z5856,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,(R Z7082 u83 83),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7375 u123 123),(R u1 Z40 1)⟩,⟨Z1133,(R Z4772 u72 72),Z1133,Z1133⟩,⟨Z1962,(R (R Z5503 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2758 u56 56),(R (R Z6358 u28 28) u92 92),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4006 u72 72),(R (R (R Z7640 u24 24) u28 28) u92 92),(R u14 Z249 14)⟩,⟨Z1350,(R Z4869 u72 72),Z1350,Z1350⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨Z2991,Z6570,Z2991,Z2991⟩⟩,⟨⟨Z529,Z4350,Z7804,Z529⟩,⟨(R u29 Z1555 29),Z5253,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3263 u123 123),(R (R Z6836 u28 28) u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z921,Z4551,Z921,Z921⟩,⟨Z1789,Z5385,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z5974,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z7109 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3793,(R (R Z7513 u28 28) u92 92),Z87⟩,⟨Z1164,(R Z4798 u72 72),Z1164,Z1164⟩,⟨(R u39 Z1983 39),Z5530,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,(R Z6432 u83 83),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4044 u72 72),(R (R Z7689 u28 28) u92 92),Z300⟩,⟨(R Z1384 u28 28),(R Z4901 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,Z5658,Z2230,Z2230⟩,⟨Z3016,Z6676,Z3016,Z3016⟩⟩,⟨⟨Z554,(R (R Z4408 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1593 93),Z5283,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3316 u120 120),Z6869,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z956,(R (R Z4607 u56 56) u120 120),Z956,Z956⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6020,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3538,Z7146,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R (R Z7569 u24 24) u83 83),(R u65 Z127 65)⟩,⟨(R Z1199 u83 83),(R Z4824 u72 72),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u39 Z2037 39),(R (R Z5568 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2895 49),(R (R Z6488 u24 24) u123 123),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z360,Z4231,(R (R (R Z7721 u28 28) u92 92) u123 123),Z360⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2259 44),Z5700,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3105,(R (R Z6737 u28 28) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4463,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1654 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2435,Z5816,Z2435,Z2435⟩,⟨Z3339,(R (R Z6984 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R (R Z4677 u56 56) u120 120),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1857,Z5451,Z1857,Z1857⟩,⟨(R Z2649 u56 56),Z6092,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3613,(R Z7271 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7335 u24 24),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),(R (R Z4716 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6216,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7606 u83 83),(R u1 Z195 1)⟩,⟨Z1304,(R Z4850 u72 72),Z1304,Z1304⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨Z2976,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z478 14),Z4288,(R Z7762 u64 64),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5233,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2319 109),Z5735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z6819 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5363,Z1752,Z1752⟩,⟨(R u113 Z2513 113),Z5861,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7086,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R (R (R Z7490 u28 28) u83 83) u92 92),(R u1 Z44 1)⟩,⟨Z1137,(R Z4777 u72 72),Z1137,Z1137⟩,⟨Z1966,Z5507,Z1966,Z1966⟩,⟨Z2769,Z6366,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z262 14),(R Z4016 u72 72),(R Z7644 u24 24),(R u14 Z262 14)⟩,⟨(R Z1355 u92 92),(R Z4875 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2185 u108 108),(R (R Z5639 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,Z6588,Z2995,Z2995⟩⟩,⟨⟨(R Z536 u12 12),Z4363,(R Z7811 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),Z5257,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5754,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3296,Z6842,Z3296,Z3296⟩⟩,⟨⟨Z926,(R (R Z4576 u56 56) u120 120),Z926,Z926⟩,⟨Z1811,(R (R Z5399 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R Z5984 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R (R Z7118 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R (R (R Z7520 u28 28) u92 92) u123 123),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),(R Z4804 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1993 39),Z5535,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2804 39),(R (R Z6448 u64 64) u83 83),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 Z309 39),Z4190,(R (R (R Z7695 u28 28) u92 92) u123 123),(R u39 Z309 39)⟩,⟨(R (R (R Z1410 u83 83) u92 92) u123 123),Z5194,(R (R (R Z1410 u83 83) u92 92) u123 123),(R (R (R Z1410 u83 83) u92 92) u123 123)⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z5668 u56 56) u120 120),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3023,(R Z6700 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z558,Z4426,Z558,Z558⟩,⟨Z1606,(R (R Z5294 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5801,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3320,Z6875,Z3320,Z3320⟩⟩,⟨⟨Z989,Z4615,Z989,Z989⟩,⟨(R u44 Z1833 44),Z5432,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2578 49),Z6036,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R (R Z7204 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z147,Z3857,(R (R (R Z7577 u24 24) u64 64) u83 83),Z147⟩,⟨Z1232,(R Z4828 u72 72),Z1232,Z1232⟩,⟨Z2045,(R (R Z5573 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u113 Z2939 113),(R (R Z6498 u28 28) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4240 u56 56) u120 120),(R (R (R Z7730 u28 28) u92 92) u123 123),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5704 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6769,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4490,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5318,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2471 80),Z5841,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1044 29),Z4684,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z5455,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,Z6114,Z2662,Z2662⟩,⟨Z3617,(R (R Z7309 u28 28) u92 92),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7322 u83 83),(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5461,Z1871,Z1871⟩,⟨Z2670,Z6130,Z2670,Z2670⟩⟩,⟨⟨(R Z165 u12 12),Z3874,(R (R (R Z7583 u28 28) u83 83) u92 92),(R Z165 u12 12)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4836 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5578,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2952,(R (R Z6510 u28 28) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z414 1),Z4247,Z7738,(R u1 Z414 1)⟩,⟨(R u93 Z1496 93),Z5221,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z5714,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3181 u64 64),Z6801,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4502,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,(R Z7041 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7347 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z1122,Z4726,Z1122,Z1122⟩,⟨Z1951,Z5494,Z1951,Z1951⟩,⟨Z2731,(R (R Z6252 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R Z3983 u72 72),(R (R Z7622 u64 64) u83 83),(R u65 Z226 65)⟩,⟨Z1327,(R Z4858 u72 72),Z1327,Z1327⟩,⟨(R u44 Z2151 44),Z5611,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,Z6548,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z499 76),Z4322,(R Z7774 u123 123),(R u76 Z499 76)⟩,⟨(R u93 Z1530 93),Z5242,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z5740,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R (R Z6827 u24 24) u123 123),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5373,Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z5868,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7098 u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R Z7499 u83 83) u123 123),(R u65 Z65 65)⟩,⟨Z1143,(R Z4789 u72 72),Z1143,Z1143⟩,⟨Z1971,(R (R Z5517 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2780,(R Z6396 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z292,(R (R (R Z4033 u56 56) u72 72) u120 120),(R Z7663 u24 24),Z292⟩,⟨Z1360,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2193 44),(R (R Z5647 u56 56) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3005,Z6620,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z544 76),Z4380,(R Z7841 u64 64),(R u76 Z544 76)⟩,⟨(R u93 Z1580 93),Z5266,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,Z6850,Z3306,Z3306⟩⟩,⟨⟨Z932,Z4595,Z932,Z932⟩,⟨(R Z1817 u103 103),Z5411,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z5994,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,(R (R Z7125 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,Z7553,(R u1 Z102 1)⟩,⟨Z1184,(R Z4812 u72 72),Z1184,Z1184⟩,⟨(R u39 Z2001 39),Z5548,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2831,(R Z6460 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R Z347 u72 72),Z4206,(R (R (R Z7703 u28 28) u92 92) u123 123),(R Z347 u72 72)⟩,⟨(R u29 Z1473 29),Z5203,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2245 44),Z5688,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3066 44),(R Z6719 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4446,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5300,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2398 45),Z5808,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,(R (R Z6890 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1027,(R (R Z4658 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1845,Z5443,Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z6062,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R (R Z7240 u28 28) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7327 u83 83),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),Z4702,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5470,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u120 120),Z6146,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3878,(R (R (R (R Z7587 u28 28) u64 64) u83 83) u92 92),(R u76 Z176 76)⟩,⟨(R u29 Z1267 29),(R Z4840 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2961,(R (R Z6518 u28 28) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4252,Z7744,(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),Z5225,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5720,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3197,(R (R (R Z6807 u28 28) u83 83) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4510,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1734,Z5338,Z1734,Z1734⟩,⟨(R u113 Z2506 113),Z5852,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,(R (R Z7057 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7362,(R u1 Z37 1)⟩,⟨Z1128,(R Z4769 u72 72),Z1128,Z1128⟩,⟨Z1957,(R (R Z5499 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2754,(R Z6292 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),(R Z3998 u72 72),(R (R (R Z7637 u24 24) u28 28) u92 92),(R u65 Z239 65)⟩,⟨Z1341,(R Z4865 u72 72),Z1341,Z1341⟩,⟨Z2170,Z5620,Z2170,Z2170⟩,⟨Z2988,(R Z6564 u123 123),Z2988,Z2988⟩⟩,⟨⟨(R Z510 u78 78),Z4336,(R Z7795 u64 64),(R Z510 u78 78)⟩,⟨(R Z1552 u78 78),Z5247,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2329,Z5746,Z2329,Z2329⟩,⟨(R Z3259 u123 123),(R (R Z6831 u28 28) u92 92),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z907,Z4546,Z907,Z907⟩,⟨Z1763,Z5381,Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z5954,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R (R Z7106 u64 64) u83 83),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R Z7509 u24 24),(R u65 Z69 65)⟩,⟨Z1147,(R (R (R Z4795 u56 56) u72 72) u120 120),Z1147,Z1147⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R Z2784 u120 120),(R (R (R Z6408 u28 28) u83 83) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4039 u72 72),(R (R Z7684 u24 24) u64 64),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1381 u28 28),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,Z5652,Z2205,Z2205⟩,⟨Z3011,Z6656,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z548 76),Z4403,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3313,Z6858,Z3313,Z3313⟩⟩,⟨⟨Z944,Z4604,Z944,Z944⟩,⟨(R u44 Z1823 44),Z5417,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R Z7136 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7562 u123 123),(R u65 Z116 65)⟩,⟨(R Z1196 u83 83),(R Z4819 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u39 Z2032 39),Z5556,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6476 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4220,(R (R (R Z7711 u28 28) u64 64) u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),(R (R Z5694 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u123 123),Z6734,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4455 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1646 80),Z5306,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2420 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z6974 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z4664,(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6080,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3594,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R (R (R Z7332 u24 24) u28 28) u92 92),(R u65 Z24 65)⟩,⟨Z1102,(R (R Z4711 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1931,(R (R Z5477 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2681,(R (R Z6190 u28 28) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z187 76),Z3882,(R Z7597 u83 83),(R u76 Z187 76)⟩,⟨(R u93 Z1292 93),(R Z4847 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,(R (R (R Z6526 u28 28) u92 92) u123 123),Z2970,Z2970⟩⟩,⟨⟨Z459,Z4276,Z7754,Z459⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z5732,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,(R Z6815 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4525,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1749,Z5358,Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3428,(R Z7083 u24 24),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z7376 u64 64),(R u1 Z41 1)⟩,⟨Z1134,(R Z4773 u72 72),Z1134,Z1134⟩,⟨Z1963,(R (R Z5504 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2759,(R (R Z6359 u28 28) u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u14 Z255 14),(R Z4007 u72 72),(R (R (R (R Z7641 u24 24) u28 28) u92 92) u123 123),(R u14 Z255 14)⟩,⟨Z1351,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1351,Z1351⟩,⟨Z2182,(R (R Z5634 u56 56) u120 120),Z2182,Z2182⟩,⟨Z2992,Z6572,Z2992,Z2992⟩⟩,⟨⟨Z530,(R (R Z4354 u56 56) u120 120),(R Z7806 u123 123),Z530⟩,⟨(R u29 Z1556 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5750,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3291,(R (R (R Z6838 u28 28) u64 64) u92 92),Z3291,Z3291⟩⟩,⟨⟨Z922,Z4564,Z922,Z922⟩,⟨Z1799,(R (R Z5386 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z5976,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,(R Z7110 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R (R Z7514 u28 28) u92 92),Z88⟩,⟨Z1167,(R Z4800 u72 72),Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z5531,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),(R Z6436 u83 83),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z302,(R Z4046 u72 72),(R (R Z7691 u28 28) u92 92),Z302⟩,⟨(R (R Z1407 u83 83) u92 92),(R Z4902 u72 72),(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨Z2233,(R (R Z5659 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4409,Z555,Z555⟩,⟨(R u93 Z1594 93),Z5284,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5788,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩,⟨⟨Z959,(R (R Z4608 u56 56) u120 120),Z959,Z959⟩,⟨(R u44 Z1829 44),(R (R Z5427 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2575,(R Z6024 u123 123),Z2575,Z2575⟩,⟨Z3540,Z7147,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3853,(R (R Z7570 u24 24) u83 83),(R u65 Z129 65)⟩,⟨(R Z1200 u83 83),(R Z4825 u72 72),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u39 Z2039 39),Z5569,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2916,(R (R Z6492 u24 24) u64 64),Z2916,Z2916⟩⟩,⟨⟨Z366,Z4232,(R (R (R Z7722 u28 28) u64 64) u92 92),Z366⟩,⟨(R u93 Z1488 93),Z5212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5701,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4466,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u44 Z2440 44),Z5838,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3341,(R (R Z6987 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1040 u83 83) u92 92),(R (R Z4679 u56 56) u120 120),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1860,Z5452,Z1860,Z1860⟩,⟨(R Z2650 u56 56),(R Z6096 u123 123),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7337 u24 24),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z4718 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,(R (R Z5490 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6220,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R (R Z7611 u64 64) u83 83),(R u1 Z200 1)⟩,⟨Z1307,(R Z4852 u72 72),Z1307,Z1307⟩,⟨Z2136,(R (R Z5604 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2978,Z6534,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4298 u56 56) u120 120),(R (R Z7768 u64 64) u123 123),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),Z5234,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z5736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6820 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4533,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,Z5364,Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7089,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7491 u83 83),(R u1 Z45 1)⟩,⟨Z1138,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1138,Z1138⟩,⟨Z1967,Z5508,Z1967,Z1967⟩,⟨Z2770,Z6368,Z2770,Z2770⟩⟩,⟨⟨Z263,(R Z4023 u72 72),(R Z7652 u24 24),Z263⟩,⟨(R Z1356 u92 92),(R (R (R Z4885 u56 56) u72 72) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2186 u108 108),Z5642,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,(R Z6598 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z539 76),Z4366,(R Z7814 u64 64),(R u76 Z539 76)⟩,⟨(R u29 Z1566 29),Z5258,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3297,Z6843,Z3297,Z3297⟩⟩,⟨⟨Z927,Z4579,Z927,Z927⟩,⟨(R Z1812 u103 103),Z5402,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z5986 u28 28) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R (R Z7119 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R (R (R Z7521 u28 28) u64 64) u92 92),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),(R Z4806 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1996 39),Z5537,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2805,(R (R (R Z6450 u24 24) u28 28) u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u39 Z310 39),Z4192,(R (R (R Z7696 u28 28) u64 64) u92 92),(R u39 Z310 39)⟩,⟨(R (R (R Z1411 u83 83) u92 92) u123 123),Z5197,(R (R (R Z1411 u83 83) u92 92) u123 123),(R (R (R Z1411 u83 83) u92 92) u123 123)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5669,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3052,(R Z6704 u123 123),Z3052,Z3052⟩⟩,⟨⟨Z564,Z4427,Z564,Z564⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5295,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2394 45),Z5802,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,(R Z6877 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z992,Z4616,Z992,Z992⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z6055 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,(R (R (R Z7216 u28 28) u83 83) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z148,Z3861,(R (R (R Z7578 u28 28) u83 83) u92 92),Z148⟩,⟨Z1238,(R Z4829 u72 72),Z1238,Z1238⟩,⟨Z2048,Z5574,Z2048,Z2048⟩,⟨(R Z2942 u123 123),(R (R Z6500 u28 28) u92 92),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4242,(R (R (R Z7731 u28 28) u64 64) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5707,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6773,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4491,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),Z5842,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1050 29),Z4686,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z5457,Z1867,Z1867⟩,⟨Z2663,(R Z6122 u24 24),Z2663,Z2663⟩,⟨Z3618,Z7311,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7323 u83 83),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5463,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2674,Z6132,Z2674,Z2674⟩⟩,⟨⟨(R Z166 u12 12),Z3875,(R (R (R Z7584 u28 28) u83 83) u92 92),(R Z166 u12 12)⟩,⟨Z1254,(R Z4837 u72 72),Z1254,Z1254⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5579,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2953,(R (R Z6512 u28 28) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R Z7740 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5222,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z5715,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3182 u64 64),Z6803,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4506,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,Z5335,Z1723,Z1723⟩,⟨(R u49 Z2491 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3393,(R (R Z7042 u28 28) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R (R (R Z7351 u28 28) u92 92) u123 123),(R u65 Z34 65)⟩,⟨Z1124,Z4728,Z1124,Z1124⟩,⟨Z1953,(R (R Z5495 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2734,Z6258,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),(R Z3988 u72 72),(R (R (R Z7633 u24 24) u28 28) u92 92),(R u65 Z227 65)⟩,⟨(R Z1328 u28 28),(R Z4859 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2152 44),(R (R Z5613 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,Z6552,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z500 76),Z4326,(R Z7775 u64 64),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3245,(R (R Z6828 u24 24) u64 64),Z3245,Z3245⟩⟩,⟨⟨Z883,(R (R Z4538 u56 56) u120 120),Z883,Z883⟩,⟨Z1760,Z5375,Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z7099 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z7500 u64 64) u83 83),(R u65 Z66 65)⟩,⟨Z1144,(R Z4790 u72 72),Z1144,Z1144⟩,⟨Z1972,Z5519,Z1972,Z1972⟩,⟨(R Z2781 u120 120),(R (R Z6402 u24 24) u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4034 u56 56) u72 72) u120 120),(R (R Z7665 u24 24) u123 123),(R (R Z294 u72 72) u78 78)⟩,⟨Z1374,(R Z4891 u72 72),Z1374,Z1374⟩,⟨(R u44 Z2197 44),(R (R Z5648 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3006,(R Z6626 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z545 76),Z4387,(R (R Z7842 u64 64) u123 123),(R u76 Z545 76)⟩,⟨(R u93 Z1581 93),Z5267,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z5773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3309,(R Z6854 u123 123),Z3309,Z3309⟩⟩,⟨⟨Z933,Z4596,Z933,Z933⟩,⟨Z1818,(R (R Z5412 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3525,(R (R (R Z7126 u28 28) u92 92) u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,Z7554,(R u1 Z103 1)⟩,⟨Z1190,(R Z4813 u72 72),Z1190,Z1190⟩,⟨(R u39 Z2002 39),Z5550,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6462 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4215,(R (R Z7706 u28 28) u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R (R Z5204 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2247 44),(R (R Z5689 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3089,(R (R Z6720 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5302,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z5809,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z6893,Z3327,Z3327⟩⟩,⟨⟨Z1028,(R (R Z4659 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1847,Z5444,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6064,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3578,(R (R Z7242 u28 28) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7328 u83 83),(R u65 Z21 65)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5472,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2678,(R Z6166 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z181 76),Z3879,(R Z7589 u83 83),(R u76 Z181 76)⟩,⟨(R u93 Z1281 93),(R Z4842 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5583 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2962,(R (R Z6520 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z4258,Z7745,(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,(R Z6810 u83 83),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4514,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1735,Z5339,Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,Z7059,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3730,(R Z7368 u123 123),(R u1 Z38 1)⟩,⟨Z1131,(R Z4770 u72 72),Z1131,Z1131⟩,⟨Z1960,Z5501,Z1960,Z1960⟩,⟨(R Z2755 u56 56),(R Z6350 u83 83),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z244,(R Z3999 u72 72),(R (R (R Z7638 u24 24) u28 28) u92 92),Z244⟩,⟨Z1342,(R Z4866 u72 72),Z1342,Z1342⟩,⟨Z2171,(R (R Z5621 u56 56) u120 120),Z2171,Z2171⟩,⟨Z2989,(R Z6566 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z512,Z4343,(R (R Z7796 u64 64) u123 123),Z512⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R (R Z5747 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3260 u123 123),(R (R Z6833 u28 28) u92 92),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z908,Z4547,Z908,Z908⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R (R (R Z7107 u24 24) u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R (R Z7511 u24 24) u64 64),(R u65 Z70 65)⟩,⟨Z1148,(R Z4796 u72 72),Z1148,Z1148⟩,⟨Z1976,(R (R Z5528 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2785,(R Z6412 u83 83),Z2785,Z2785⟩⟩,⟨⟨(R Z298 u78 78),(R Z4042 u72 72),(R (R (R Z7687 u24 24) u64 64) u123 123),(R Z298 u78 78)⟩,⟨(R Z1382 u28 28),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨Z3012,Z6660,Z3012,Z3012⟩⟩,⟨⟨Z550,(R (R Z4405 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1591 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2381 u78 78),(R (R Z5783 u56 56) u120 120),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3314 u120 120),(R Z6861 u123 123),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z953,(R (R Z4605 u56 56) u120 120),Z953,Z953⟩,⟨(R u44 Z1826 44),Z5420,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3533,(R Z7143 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R (R (R (R Z7567 u24 24) u28 28) u83 83) u92 92),(R u65 Z118 65)⟩,⟨(R Z1197 u83 83),(R (R (R Z4822 u56 56) u72 72) u120 120),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u39 Z2034 39),Z5558,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6480 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z354,Z4227,(R (R Z7718 u28 28) u92 92),Z354⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2254 44),(R (R Z5698 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z6735 u83 83),(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4458,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u80 Z1648 80),(R (R Z5307 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 Z2421 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R (R Z6981 u24 24) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z4666,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1854,Z5449,Z1854,Z1854⟩,⟨(R (R Z2626 u83 83) u123 123),Z6084,(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,⟨Z3595,Z7249,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7333 u24 24),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z4714 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1934,Z5478,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R (R Z6192 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3883,(R (R Z7603 u83 83) u123 123),(R Z190 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4848 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5598,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,(R (R (R Z6528 u28 28) u92 92) u123 123),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z465 14),Z4278,(R Z7758 u64 64),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5231 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R (R Z6817 u64 64) u83 83),Z3207,Z3207⟩⟩,⟨⟨Z830,Z4526,Z830,Z830⟩,⟨Z1750,Z5360,Z1750,Z1750⟩,⟨(R u113 Z2511 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R (R Z7084 u28 28) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7383,(R u1 Z42 1)⟩,⟨Z1135,(R Z4774 u72 72),Z1135,Z1135⟩,⟨Z1964,(R (R Z5505 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2760 u56 56),(R (R Z6360 u28 28) u92 92),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4011 u72 72),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u92 92),(R u14 Z258 14)⟩,⟨Z1353,(R Z4873 u72 72),Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z5635,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,Z6580,Z2993,Z2993⟩⟩,⟨⟨Z531,(R (R Z4356 u56 56) u120 120),(R Z7807 u64 64),Z531⟩,⟨(R u29 Z1557 29),Z5255,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z5751,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z6839,Z3293,Z3293⟩⟩,⟨⟨Z923,Z4568,Z923,Z923⟩,⟨Z1800,Z5387,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R Z5978 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R (R Z7116 u24 24) u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R (R Z7516 u28 28) u92 92),(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),(R Z4802 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1987 39),Z5532,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2802,(R Z6440 u83 83),Z2802,Z2802⟩⟩,⟨⟨Z305,(R Z4047 u72 72),(R (R Z7692 u28 28) u92 92),Z305⟩,⟨(R (R (R Z1408 u83 83) u92 92) u123 123),(R Z4903 u72 72),(R (R (R Z1408 u83 83) u92 92) u123 123),(R (R (R Z1408 u83 83) u92 92) u123 123)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5660,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3019,Z6692,Z3019,Z3019⟩⟩,⟨⟨Z556,Z4418,Z556,Z556⟩,⟨(R u93 Z1595 93),Z5292,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z5797,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,(R Z6872 u123 123),Z3318,Z3318⟩⟩,⟨⟨Z960,Z4611,Z960,Z960⟩,⟨Z1830,Z5428,Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z6026 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3543,(R Z7151 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3854,(R (R Z7572 u24 24) u83 83),(R Z139 u83 83)⟩,⟨Z1228,(R Z4826 u72 72),Z1228,Z1228⟩,⟨Z2041,Z5571,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z6494 u28 28) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4238 u56 56) u120 120),(R (R (R Z7725 u28 28) u92 92) u123 123),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5702 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6759,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,Z4467,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5839 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3351,(R (R Z6989 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z4680 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1863,Z5453,Z1863,Z1863⟩,⟨(R Z2651 u56 56),(R Z6098 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3615,(R Z7282 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z7343 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R (R Z4719 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,Z5491,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z6242 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3895 u72 72),(R Z7618 u83 83),(R u1 Z207 1)⟩,⟨Z1315,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1315,Z1315⟩,⟨(R u44 Z2140 44),Z5605,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4300 u56 56) u120 120),Z7770,(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5236,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2321 109),Z5737,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),(R Z6821 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R (R Z7095 u24 24) u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7495 u83 83),(R u65 Z62 65)⟩,⟨Z1139,(R Z4781 u72 72),Z1139,Z1139⟩,⟨Z1968,Z5514,Z1968,Z1968⟩,⟨Z2777,Z6378,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z267 14),(R Z4027 u72 72),(R Z7654 u24 24),(R u14 Z267 14)⟩,⟨(R Z1357 u92 92),(R Z4886 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2187,(R (R Z5643 u56 56) u120 120),Z2187,Z2187⟩,⟨Z2997,(R Z6600 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z541 76),Z4371,(R Z7816 u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5760,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3300,(R Z6846 u123 123),Z3300,Z3300⟩⟩,⟨⟨Z929,Z4580,Z929,Z929⟩,⟨(R Z1813 u103 103),(R (R Z5408 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z5988 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R (R Z7120 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,Z7526,(R u1 Z99 1)⟩,⟨Z1177,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1177,Z1177⟩,⟨(R u39 Z1998 39),(R (R Z5538 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2807 39),(R (R (R Z6451 u24 24) u28 28) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z320 39),Z4194,(R (R Z7697 u28 28) u92 92),(R u39 Z320 39)⟩,⟨(R u29 Z1468 29),Z5198,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5673,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3054,(R (R Z6712 u64 64) u123 123),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4434,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5297,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z5803 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3322,(R Z6882 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z993,Z4650,Z993,Z993⟩,⟨(R u44 Z1835 44),(R (R Z5439 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2586 49),(R Z6056 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3569,(R (R (R Z7227 u24 24) u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,(R (R (R Z7579 u28 28) u83 83) u92 92),(R Z162 u12 12)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4831 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2067,Z5575,Z2067,Z2067⟩,⟨Z2946,(R (R Z6502 u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4243,(R (R (R (R Z7732 u28 28) u64 64) u92 92) u123 123),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5708,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6774,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4494,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5323 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2477 80),(R (R Z5843 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3359,(R Z7015 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1051 29),Z4687,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),Z5458,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,(R Z6124 u24 24),Z2664,Z2664⟩,⟨Z3619,Z7314,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7324 u83 83),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R (R Z4695 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5466,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2675 u120 120),Z6136,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z167 u12 12),Z3876,(R (R (R Z7585 u28 28) u83 83) u92 92),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),(R Z4838 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5580,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2958,(R (R Z6514 u28 28) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),Z4250,Z7742,(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5223,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2304 45),Z5716,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3183,(R Z6805 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z759 80),Z4507,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1725,(R (R Z5336 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u49 Z2492 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,Z7054,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R (R (R Z7352 u28 28) u64 64) u92 92),Z35⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨Z1954,Z5496,Z1954,Z1954⟩,⟨Z2743,Z6272,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R (R (R Z7634 u24 24) u28 28) u92 92),(R u65 Z232 65)⟩,⟨(R Z1329 u28 28),(R Z4861 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨Z2986,Z6556,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z501 76),Z4334,(R Z7786 u64 64),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),Z5244,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z5744,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,(R (R Z6829 u28 28) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z894,(R (R Z4539 u56 56) u120 120),Z894,Z894⟩,⟨Z1761,(R (R Z5378 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R Z7101 u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R (R (R Z7501 u24 24) u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z1145,(R Z4792 u72 72),Z1145,Z1145⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨(R Z2782 u120 120),(R (R Z6404 u24 24) u83 83),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4035 u56 56) u72 72) u120 120),(R (R Z7666 u24 24) u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨Z1376,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2198 44),(R (R Z5649 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3008,(R Z6628 u64 64),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z546 76),Z4397,(R (R Z7852 u64 64) u123 123),(R u76 Z546 76)⟩,⟨(R u93 Z1582 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z5776,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3311 u120 120),(R Z6855 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z934,Z4600,Z934,Z934⟩,⟨(R u44 Z1820 44),(R (R Z5413 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),Z5998,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R (R (R Z7127 u28 28) u64 64) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R Z7555 u123 123),(R u1 Z104 1)⟩,⟨Z1194,(R Z4814 u72 72),Z1194,Z1194⟩,⟨(R u39 Z2003 39),Z5554,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2835 u120 120),(R Z6464 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4216,(R (R Z7709 u28 28) u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),Z5205,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2248 44),Z5691,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3099 u108 108) u123 123),Z6725,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1640 80),(R (R Z5303 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2411 109),Z5810,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R (R Z6906 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z1031,(R (R Z4660 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1848,Z5445,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6068,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,(R (R Z7243 u28 28) u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7330 u83 83) u123 123),(R u65 Z22 65)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5475,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2679 u120 120),(R Z6184 u83 83),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3880,(R Z7592 u83 83),(R u76 Z182 76)⟩,⟨(R u93 Z1286 93),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,(R (R Z6522 u28 28) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z452 65),Z4260,(R Z7746 u123 123),(R u65 Z452 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5228,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2314 109),Z5722,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,(R Z6812 u83 83),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z813 80),Z4518,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1736,Z5347,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z5854,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R Z7066 u123 123),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7369 u64 64),(R u1 Z39 1)⟩,⟨Z1132,(R Z4771 u72 72),Z1132,Z1132⟩,⟨Z1961,Z5502,Z1961,Z1961⟩,⟨(R Z2757 u56 56),(R Z6352 u83 83),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,(R Z4002 u72 72),(R (R (R Z7639 u24 24) u28 28) u92 92),Z247⟩,⟨Z1343,(R Z4867 u72 72),Z1343,Z1343⟩,⟨Z2179,Z5624,Z2179,Z2179⟩,⟨Z2990,(R Z6568 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z524,Z4345,Z7803,Z524⟩,⟨(R u29 Z1554 29),Z5252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R (R Z5748 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R (R Z6834 u28 28) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z920,Z4548,Z920,Z920⟩,⟨(R u39 Z1770 39),Z5384,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z5964,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R Z7108 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R (R Z7512 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1160,(R Z4797 u72 72),Z1160,Z1160⟩,⟨(R u39 Z1980 39),Z5529,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2786 u120 120),(R Z6426 u83 83),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4043 u72 72),(R (R Z7688 u28 28) u92 92),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1383 u28 28),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2215,Z5656,Z2215,Z2215⟩,⟨Z3015,Z6664,Z3015,Z3015⟩⟩,⟨⟨Z551,(R (R Z4407 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1592 93),Z5282,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,(R (R Z5784 u56 56) u120 120),Z2382,Z2382⟩,⟨(R Z3315 u120 120),(R Z6862 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z954,(R (R Z4606 u56 56) u120 120),Z954,Z954⟩,⟨(R u44 Z1827 44),Z5425,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2557 113),Z6012,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,(R Z7144 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R (R Z7568 u24 24) u83 83),(R u65 Z125 65)⟩,⟨Z1198,(R Z4823 u72 72),Z1198,Z1198⟩,⟨(R u39 Z2035 39),Z5567,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2839 u103 103),(R Z6484 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z357,Z4228,(R (R Z7720 u28 28) u92 92),Z357⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2256 44),Z5699,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6736 u24 24),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4462,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u80 Z1652 80),(R (R Z5308 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u109 Z2424 109),Z5815,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,(R (R Z6982 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z1038 u83 83),Z4668,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1856,(R (R Z5450 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2628,Z6088,Z2628,Z2628⟩,⟨Z3596,Z7269,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R Z7334 u24 24),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z4715 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1936,Z5480,Z1936,Z1936⟩,⟨(R u49 Z2688 49),Z6212,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,Z3884,(R (R Z7604 u64 64) u83 83),Z194⟩,⟨(R u93 Z1299 93),(R Z4849 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5601,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2975,(R (R (R Z6530 u28 28) u64 64) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z476 14),Z4280,Z7760,(R u14 Z476 14)⟩,⟨(R u29 Z1507 29),Z5232,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,(R (R (R Z6818 u24 24) u28 28) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z5362,Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7085,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R (R Z7489 u24 24) u83 83),(R u1 Z43 1)⟩,⟨Z1136,(R Z4775 u72 72),Z1136,Z1136⟩,⟨Z1965,Z5506,Z1965,Z1965⟩,⟨Z2768,Z6364,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z261 14),(R Z4015 u72 72),(R Z7643 u24 24),(R u14 Z261 14)⟩,⟨(R Z1354 u92 92),(R Z4874 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2184 u108 108),Z5638,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,Z6584,Z2994,Z2994⟩⟩,⟨⟨(R Z534 u12 12),Z4362,Z7809,(R Z534 u12 12)⟩,⟨(R u29 Z1564 29),Z5256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z5752,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,Z6840,Z3294,Z3294⟩⟩,⟨⟨Z924,(R (R Z4574 u56 56) u120 120),Z924,Z924⟩,⟨Z1801,Z5389,Z1801,Z1801⟩,⟨(R u49 Z2529 49),(R Z5980 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7117 u24 24) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R (R Z7519 u28 28) u92 92),(R u1 Z90 1)⟩,⟨(R Z1171 u24 24),(R Z4803 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1989 39),Z5533,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2803 39),(R (R Z6444 u83 83) u123 123),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z308,(R Z4048 u72 72),(R (R Z7693 u28 28) u92 92),Z308⟩,⟨(R (R Z1409 u92 92) u123 123),Z5193,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R Z2237 u108 108),Z5662,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3020,(R Z6696 u123 123),Z3020,Z3020⟩⟩,⟨⟨Z557,Z4422,Z557,Z557⟩,⟨Z1604,Z5293,Z1604,Z1604⟩,⟨(R u45 Z2386 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R Z6873 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z962,Z4614,Z962,Z962⟩,⟨(R u44 Z1832 44),Z5429,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2577 49),Z6030,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3563,(R Z7202 u83 83),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3855,(R (R Z7575 u24 24) u83 83),Z141⟩,⟨Z1229,(R Z4827 u72 72),Z1229,Z1229⟩,⟨Z2043,Z5572,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R (R Z6496 u28 28) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4239 u56 56) u120 120),(R (R (R Z7728 u28 28) u92 92) u123 123),(R Z375 u16 16)⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5703 u56 56) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6763 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4470,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z5840,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,(R (R (R Z6991 u28 28) u64 64) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z1042,Z4682,Z1042,Z1042⟩,⟨(R Z1865 u108 108),Z5454,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,(R Z6100 u64 64),Z2652,Z2652⟩,⟨Z3616,(R Z7307 u83 83),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7344 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),Z4722,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,Z5492,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R Z6244 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3927,(R Z7620 u83 83),(R Z218 u13 13)⟩,⟨Z1316,(R Z4856 u72 72),Z1316,Z1316⟩,⟨Z2145,Z5606,Z2145,Z2145⟩,⟨Z2982,Z6538,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z489 76),Z4318,Z7771,(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),Z5238,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z6823 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5369 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R (R (R Z7096 u28 28) u83 83) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7496 u83 83),(R u65 Z63 65)⟩,⟨Z1140,(R Z4782 u72 72),Z1140,Z1140⟩,⟨Z1969,Z5515,Z1969,Z1969⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨Z270,(R Z4030 u72 72),(R (R Z7659 u24 24) u64 64),Z270⟩,⟨Z1358,(R Z4887 u72 72),Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z5645,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2998,Z6606,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z542 76),Z4374,(R (R Z7817 u64 64) u123 123),(R u76 Z542 76)⟩,⟨(R u29 Z1568 29),Z5261,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5768,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3302,(R Z6847 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z930,Z4583,Z930,Z930⟩,⟨(R Z1814 u103 103),Z5409,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z5990,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7122 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R Z7537 u123 123),(R u1 Z100 1)⟩,⟨Z1182,(R Z4810 u72 72),Z1182,Z1182⟩,⟨(R u39 Z1999 39),Z5539,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2809 u56 56),(R (R (R Z6452 u24 24) u28 28) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z340,Z4202,(R (R Z7699 u28 28) u92 92),Z340⟩,⟨(R u29 Z1470 29),Z5199,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2241 u123 123),Z5675,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u44 Z3055 44),Z6717,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4435,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5298,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5806,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3323,(R (R Z6883 u64 64) u123 123),Z3323,Z3323⟩⟩,⟨⟨Z999,Z4652,Z999,Z999⟩,⟨(R u44 Z1836 44),Z5441,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2588 49),(R (R Z6058 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,(R Z7230 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R (R (R Z7580 u28 28) u83 83) u92 92),(R Z163 u12 12)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5576,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2947,(R (R Z6503 u28 28) u92 92),Z2947,Z2947⟩⟩,⟨⟨Z406,Z4244,Z7733,Z406⟩,⟨(R u93 Z1494 93),Z5219,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5710,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6794 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4498 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5324,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2481 80),Z5845,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3361,(R Z7026 u64 64),Z3361,Z3361⟩⟩,⟨⟨Z1065,Z4688,Z1065,Z1065⟩,⟨(R Z1869 u108 108),Z5459,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2668,(R (R Z6126 u28 28) u92 92),Z2668,Z2668⟩,⟨Z3620,(R (R Z7320 u24 24) u83 83),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34646 ok34646)
