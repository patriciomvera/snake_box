import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1130538759688732742) (lf 57349)) (node (lf 7969822186296669536392) (lf 123156242071648) (lf 135255768875116) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 7084333437505344225310) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 963875879145603136) (lf 6510321749) (lf 6510321749))) (node (node (lf 22541666230281) (lf 3211625) (lf 17180983304) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 783705508321542160) (lf 1153051259327840312) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 783718699776720936) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 1130494775062216712) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 83568521404440) (lf 972868788372684812) (lf 7527046286980976582788)) (node (lf 95119232770189) (lf 6715425574329711493144) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 819749698503360556) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233612) (lf 16845537300) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321931657349) (lf 900827139535339566) (lf 90170020102166) (lf 86321931657349)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 117659421818926) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050138345532) (lf 891802896575283236) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335443) (lf 3440955) (lf 140753058881640) (lf 1335443)) (node (lf 846763051944411276) (lf 6346364587667236257808) (lf 972886382169604132) (lf 846763051944411276)) (node (lf 833265998702641304) (lf 819742001116659742) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338079) (lf 918844283468480584) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001325701) (lf 3449251) (lf 1153012773199069192) (lf 92919001325701)) (node (lf 22542605918217) (lf 7527136352371890192400) (lf 1153055658179723332) (lf 22542605918217)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1130538755527983112) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 107212853379100) (lf 90169483231246) (lf 9731956871)) (node (lf 7449468943) (lf 7896125281440327368728) (lf 7449468943) (lf 7449468943)) (node (lf 7181279307) (lf 8265060173910305767468) (lf 7181279307) (lf 7181279307)) (node (lf 1990771) (lf 1098963531162615828) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371475) (lf 107214464319540) (lf 91270471270436) (lf 47830836371475)) (node (lf 134702859460757) (lf 8265006121918684200988) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 105565196386356) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 138003206160422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 5460875831733246869512) (lf 11074084997)) (node (lf 303139) (lf 7084261372214724771856) (lf 9076626837863919976486) (lf 303139)) (node (lf 1564827) (lf 7896125284738862252062) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 123158993305676) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624254603) (lf 756694357259911184) (lf 1108004264716713992) (lf 13624254603)) (node (lf 7046766601) (lf 123154966773776) (lf 1099005866923688040) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 1008898681950863400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 138003205947404) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 774711505823563816) (lf 1153012773601722382) (lf 1140957193)) (node (lf 3154452497) (lf 6641539521041959993372) (lf 3154452497) (lf 3154452497)) (node (lf 13758980293) (lf 6715425586424339398702) (lf 13758980293) (lf 13758980293)) (node (lf 68727329169461) (lf 1130531059885998102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 130853024677926) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 85769423847452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 98964368916532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391763) (lf 1130531062167699512) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 8707529810309797806088) (lf 4764852231)) (node (lf 95119098552453) (lf 6420241635954756255760) (lf 1153049059096592422) (lf 95119098552453)) (node (lf 8389107765) (lf 6420241649148895789096) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 14362312790) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 10939924496) (lf 8707529812508821061644) (lf 112710479093899)) (node (lf 1044936279962468488) (lf 86871619387416) (lf 1153055660864077932) (lf 1044936279962468488)) (node (lf 15503777927) (lf 783720898799976492) (lf 15503777927) (lf 15503777927)) (node (lf 128108407095464) (lf 1130504671069667342) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 14496727060) (lf 7748434236364146507923)) (node (lf 11216124825265393434640) (lf 756690507627036700) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1958031) (lf 864786794288775214) (lf 1958031) (lf 1958031)) (node (lf 1112522164304265398) (lf 15570526312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428896601853558792) (lf 112161125793868) (lf 135253084520516) (lf 10330428896601853558792)) (node (lf 1515577) (lf 756691604454309918) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 12214501430) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1130534361507938372) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 138004548747372) (lf 1106053)) (node (lf 253979) (lf 13087244400) (lf 17181884534) (lf 253979)) (node (lf 106115288719541) (lf 783713204902936606) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 12885590080) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 972867688592605192) (lf 79791760533807327459983364)) (node (lf 96218610196615) (lf 7527082309176361648144) (lf 972886384317087812) (lf 96218610196615)) (node (lf 12819292319) (lf 95668786282536) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 83571205759000) (lf 972885281047347212) (lf 25840603766799)) (node (lf 846771849111306380) (lf 8264952076524132401176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270277) (lf 8265006130714777223212) (lf 14564270277) (lf 14564270277)) (node (lf 1067481769849749676) (lf 1130494775867523092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 95668451278894) (lf 14496743446) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 8264952078723155656732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 95665834033198) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248813248) (lf 1130531060825522212) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1099008061853302892) (lf 872488965)) (node (lf 8117414155484147122316) (lf 83572547584016) (lf 9076689887159191650340) (lf 8117414155484147122316)) (node (lf 499763) (lf 7527136360068471586846) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 13422461000) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187435657) (lf 3219847) (lf 972885280778911752) (lf 110511187435657)) (node (lf 7046766631) (lf 864770301614358544) (lf 1098997069622706246) (lf 7046766631)) (node (lf 680003) (lf 864783494948585512) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 698139315498287116) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 10469531676) (lf 108861181181966) (lf 96217938911371)) (node (lf 131403384938639) (lf 1008889885857841176) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1008900880974118956) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 10403102742) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 12215148598) (lf 14496858148) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 7527172387765978988572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 109963242962996) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 1071947981182058534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 6124958618387998687240) (lf 13221601413)) (node (lf 1351843) (lf 86871082516496) (lf 8707745999584586399782) (lf 1351843)) (node (lf 2056371) (lf 86868935475230) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 14362001492) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143932939) (lf 819744752043212816) (lf 1153049057083326472) (lf 42333143932939)) (node (lf 128104447402149) (lf 5829873772398985314328) (lf 140753327816812) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 963862686750916648) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 1071941932861472780) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956873) (lf 819747494782369827) (lf 8707754993589701623822) (lf 9731956873)) (node (lf 7583686673) (lf 7895918118056491204636) (lf 7583686673) (lf 7583686673)) (node (lf 15906611405) (lf 98967723868206) (lf 15906611405) (lf 15906611405)) (node (lf 134706416615604) (lf 11007123492) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7895918115861830975622) (lf 109959484866627) (lf 108863999754296) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 963856090486456348) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622395033) (lf 7527136373262611120182) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162391) (lf 1130538758749208632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 7305586267904576503816) (lf 9597689991)) (node (lf 99517413499013) (lf 7379472327789397770256) (lf 1153055656166457382) (lf 99517413499013)) (node (lf 12953559221) (lf 7379472340983537303592) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1015920) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 702645109250031640) (lf 101164465455116) (lf 95118293082253)) (node (lf 11611234443) (lf 92369177608216) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 95669054717996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 118757658837006) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 17181081620) (lf 46731190509587)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 1843405) (lf 900815590502498350) (lf 1843405) (lf 1843405)) (node (lf 7986913337) (lf 15973179502) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462613) (lf 13691805772) (lf 134153707094086) (lf 101715094462613)) (node (lf 35737953558569) (lf 92369580261406) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 123157516910646) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 1130538759554515012) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 138005219836022) (lf 1597573)) (node (lf 1269907) (lf 1597552) (lf 8560036937906308562980) (lf 1269907)) (node (lf 106115288719513) (lf 810734799982854174) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 1008911877969543232) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209028) (lf 3162479) (lf 9002749773083725561864) (lf 79791760605869320014209028)) (node (lf 6715398561535624495238) (lf 98965710602256) (lf 1071975471724216388) (lf 6715398561535624495238)) (node (lf 141300197744825) (lf 8264952085320225423400) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 138003205914632) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 878296495806578716) (lf 1098997065730392076) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 100065759117336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 7527172396562072010796) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503521126143666995246) (lf 891797948303196180) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733704834072708) (lf 11678277678) (lf 6789140491931134230550) (lf 810733704834072708)) (node (lf 99517816152213) (lf 7527091322972686172188) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 8264961099116549947444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 1130537657895387172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1130538762373087342) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 6641530507245635469328) (lf 8707908128071660404772) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 864777997390446622) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 123158724870216) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 8707754990291166740488) (lf 7379382255801213173892)) (node (lf 3825541157) (lf 918813496337596432) (lf 1153049061244076102) (lf 3825541157)) (node (lf 1728707) (lf 8265042157312772997160) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 810737553727979550) (lf 130851414065166) (lf 10671480967)) (node (lf 1071961176664260750) (lf 117657945423896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710789) (lf 963864886579478572) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 828744803063103510) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 105558753935395) (lf 135250937036836) (lf 100615985504407)) (node (lf 1499191) (lf 900805695703154716) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 112162266251316) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 1130538757541249062) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 8781289765007005958152) (lf 7231862348606289805445)) (node (lf 1351717) (lf 7084306408210998558736) (lf 972886382303821862) (lf 1351717)) (node (lf 9224227824150015983770) (lf 963857189998084126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843811) (lf 8322416724) (lf 843811) (lf 843811))) (node (node (lf 42333143932933) (lf 918841536031588368) (lf 9076870015751124008968) (lf 42333143932933)) (node (lf 101716168319113) (lf 8264843990133075312664) (lf 140753864687732) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 123156577386536) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108807456308923179341512744) (lf 1107970729880502284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1543675923) (lf 92369916395560) (lf 1071975468100337678) (lf 1543675923)) (node (lf 4362444817) (lf 86871887822876) (lf 4362444817) (lf 4362444817)) (node (lf 8707854107422429315212) (lf 819750797209681966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 12349300792) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 112155823800355) (lf 134152767569976) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 85770229383196) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905540248) (lf 864791192335286326) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408153) (lf 1130512371275055172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 101164197019656) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 774698309066784784) (lf 1044953873154637880) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 8264916056523206393896) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 1130481580922486792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 878296495538143256) (lf 127552744914956) (lf 112710479093893)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 1477220814650114056) (lf 810742498443296812) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727060930637) (lf 1062934733740933134) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004465157) (lf 107213927350316) (lf 972885281584218132) (lf 29139004465157)) (node (lf 16308953267) (lf 774704905331245084) (lf 16308953267) (lf 16308953267)) (node (lf 1843345) (lf 8265060175009817395246) (lf 1843345) (lf 1843345)) (node (lf 206716105818168) (lf 16846340214) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 119309428007063) (lf 8322187331) (lf 15973679214) (lf 119309428007063)) (node (lf 3825655849) (lf 7527046288075924013086) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 900825484228100160) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 1044943975603830854) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1130534363923857512) (lf 1597575)) (node (lf 10478164998020038606868) (lf 1597564) (lf 8707691955289546227748) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 810734802667208734) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832738461) (lf 12885917760) (lf 14832738461) (lf 14832738461))) (node (node (lf 92919001325703) (lf 3342703) (lf 7305658325498614562824) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 8264961079325340647440) (lf 9003056050843736145988) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 8264961092519480180776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130533257969762312) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 900805692213452828) (lf 7231799294908138962958) (lf 96216999387275)) (node (lf 3154468879) (lf 900803493995544600) (lf 3154468879) (lf 3154468879)) (node (lf 15638012041) (lf 900814491796176940) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 1044920335634071572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 107214463991860) (lf 1153030366324899862) (lf 30238650343447)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 7527136372163099492404) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 1130511269750145062) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 140754334679156) (lf 4630683653)) (node (lf 999886538786652302) (lf 702640715028725776) (lf 1153052357497307172) (lf 999886538786652302)) (node (lf 1548443) (lf 7896107270340352737310) (lf 1548443) (lf 1548443)) (node (lf 193520556818524) (lf 13690896460) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 1153030365385375752) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 79173159387152) (lf 9076897071433748742214) (lf 57728185999397)) (node (lf 55531042086981) (lf 918826688598081576) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 882790748511567884) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 89620801880094) (lf 1153011674090078222) (lf 1187857)) (node (lf 4362461229) (lf 10201464856) (lf 4362461229) (lf 4362461229)) (node (lf 59929625468941) (lf 123156845821996) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329415253) (lf 891797948437413910) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782161559) (lf 12885426211) (lf 108862791794726) (lf 118209782161559)) (node (lf 65424767508503) (lf 918820093407363100) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 12080283700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 891813891691561016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 81372987424776) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 8264898028930557345808) (lf 1071975469710950438) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 1008923972597448790) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 89619862257680) (lf 1153056753664835592) (lf 86321394720907)) (node (lf 828755251310133384) (lf 6641539518842936737816) (lf 9076897090125446414440) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 6715398563727063498796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542568) (lf 10403037198) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 1153056754067488782) (lf 12013707411)) (node (lf 7583834153) (lf 7084306414808068325404) (lf 7583834153) (lf 7583834153)) (node (lf 1827015) (lf 7527136368864564609070) (lf 1827015) (lf 1827015)) (node (lf 135805189939383) (lf 13288824902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301641) (lf 1008918477656555596) (lf 127556503011396) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 6420223629252828135454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 918834385179476022) (lf 778323) (lf 778323)) (node (lf 3440925) (lf 1130531062973005892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 127552476479496) (lf 13355901063)) (node (lf 1368103) (lf 7527055287578597376016) (lf 140751985377336) (lf 1368103)) (node (lf 4362592303) (lf 6715398561528040243240) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 10402988040) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 900803493190197272) (lf 17181016076) (lf 7526974222789667537028)) (node (lf 7315234853) (lf 8264925054926368129048) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 7527091331768779194412) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1130537656418992142) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 1062968269248233492) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 7084333436405832597532) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101141137) (lf 95665028497454) (lf 15101141137) (lf 15101141137)) (node (lf 2056435) (lf 1130494776941264932) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007049) (lf 1597524) (lf 129757942218856) (lf 119309428007049)) (node (lf 4362543157) (lf 774706005648179230) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 918839882737614912) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 1071965573368102982) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 140754334302278) (lf 90117)) (node (lf 972878684850667656) (lf 15033172035) (lf 17181802604) (lf 972878684850667656)) (node (lf 4362543145) (lf 783713202218582046) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 1008911876090396736) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133852274697) (lf 3309929) (lf 6125057697579801018376) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 95667175669776) (lf 1153052358839484472) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 828747552714588168) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1153012773467504652) (lf 1171471)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 100067101294636) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307833233580) (lf 738675560972320788) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339658901) (lf 918841538044854318) (lf 91269531746326) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 7084360458003596869660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1008901981559586862) (lf 14430134419) (lf 14430134419)) (node (lf 114852565098911132447113276) (lf 1130512369127571492) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3522875) (lf 140754334580840) (lf 1597587)) (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 8707755005684329529380) (lf 990878240020267148)) (node (lf 864792845495894168) (lf 819742001921966110) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6376054815) (lf 112163608428616) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370117) (lf 3506553) (lf 8560117987306438590472) (lf 110511187370117)) (node (lf 57727112241189) (lf 864770298930003984) (lf 1044953874094161990) (lf 57727112241189)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 140747891343368) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 85770229014556) (lf 91268994875406) (lf 96217938927759)) (node (lf 61026049777679) (lf 918817895189413912) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 918828889500385324) (lf 5167996939) (lf 5167996939)) (node (lf 7986913395) (lf 1130537656821645332) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327047) (lf 12080930868) (lf 101166076067876) (lf 30238650327047)) (node (lf 134702322458773) (lf 864776897878818844) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 900818887158333492) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 1044926383417786406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 5534662808028219293704) (lf 13221568645)) (node (lf 319523) (lf 711647911599128592) (lf 1153022670817132582) (lf 319523)) (node (lf 2056383) (lf 918821193724297246) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 13691125836) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 140751984984072) (lf 11476787339)) (node (lf 57728185999369) (lf 79173159616528) (lf 1108013066178445416) (lf 57728185999369)) (node (lf 1026932878649893058) (lf 92367298920488) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 1044920335097200652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1224988445433233416) (lf 878296496611885096) (lf 1153022669206519822) (lf 1224988445433233416)) (node (lf 7583686697) (lf 7084261378811794538524) (lf 7583686697) (lf 7583686697)) (node (lf 14832738501) (lf 7084360467899201519662) (lf 14832738501) (lf 14832738501)) (node (lf 16443654372) (lf 1071941933532561430) (lf 16443654372) (lf 16443654372))) (node (node (lf 118208171532423) (lf 918844288233209928) (lf 134151559610406) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 85770229153820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 12080513076) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178773) (lf 1071957876786708536) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 8781316786604770230280) (lf 2617434119)) (node (lf 125905692598437) (lf 6641602564839673528336) (lf 8781713119864653971494) (lf 125905692598437)) (node (lf 4094009373) (lf 6641602578033813061672) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 123153624727648) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 9664225296) (lf 82472767504396) (lf 86321394720901)) (node (lf 1044936279962452104) (lf 6641584554839210524696) (lf 1153055660998295662) (lf 1044936279962452104)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 882790748645785614) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 900827139401121836) (lf 127553281785876) (lf 1220629)) (node (lf 1466419) (lf 92369446043676) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 105564793733166) (lf 16040648847) (lf 16040648847)) (node (lf 135805122822326) (lf 16846225512) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1261038683667218440) (lf 112158508154947) (lf 17181474884) (lf 1261038683667218440)) (node (lf 35737953558581) (lf 8264898036627138740254) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 117659958689846) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 1098986071620747332) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 130856380489838) (lf 1138821)) (node (lf 221203) (lf 917539) (lf 6789149506826970382372) (lf 221203)) (node (lf 101717107974313) (lf 95668115193886) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 963875881695756352) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 8560027915313891016712) (lf 79791760605864921497911300)) (node (lf 100616656707719) (lf 810727103401459728) (lf 1153030369411907652) (lf 100616656707719)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 891797947497889800) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 10939990040) (lf 972886380558991372) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 98966247473176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012101) (lf 864785693971841068) (lf 15638012101) (lf 15638012101)) (node (lf 130307430383788) (lf 828747553519894548) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 702645114753925252) (lf 95665028358190) (lf 127553416003606) (lf 702645114753925252)) (node (lf 101716973740197) (lf 810733703155580956) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 11677859886) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248813248) (lf 1062939682415673380) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1130537662727225452) (lf 1409359877)) (node (lf 1302559) (lf 6198808649475800924176) (lf 1153030367264423972) (lf 1302559)) (node (lf 499739) (lf 864777995511398430) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 117661166649416) (lf 1827031) (lf 1827031))) (node (node (lf 110512261177481) (lf 3375485) (lf 8707745983091911983112) (lf 110512261177481)) (node (lf 31338833174537) (lf 105562780467216) (lf 1108004268877463622) (lf 31338833174537)) (node (lf 1614019) (lf 864783495753891880) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1130484879725854732) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 13087506460) (lf 14496677902) (lf 10671480971)) (node (lf 855780147877691534) (lf 10201235480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663115) (lf 94565516869676) (lf 1663115) (lf 1663115)) (node (lf 16443662515) (lf 10067337238) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 13087719478) (lf 127554355527716) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 900805693018800156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 918833285667848244) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 1130534359494672422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 7305550239107557474312) (lf 11074183301)) (node (lf 1368227) (lf 6346436645261274316816) (lf 8781532975879558823974) (lf 1368227)) (node (lf 1400987) (lf 86869740781598) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 123152819290196) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 864780748316999696) (lf 9003074032256896827400) (lf 24740957921293)) (node (lf 101716168335497) (lf 6420169582758764707864) (lf 1108016364713328750) (lf 101716168335497)) (node (lf 1026932878448541828) (lf 117659019165736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161833) (lf 1130534357749841932) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 900827139132686376) (lf 9076689875064563744782) (lf 9731940489)) (node (lf 4362444841) (lf 8264852999531353325596) (lf 4362444841) (lf 4362444841)) (node (lf 14832738445) (lf 819750795330633774) (lf 14832738445) (lf 14832738445)) (node (lf 134706416615604) (lf 16845668388) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900690) (lf 109964250021960) (lf 14497022008) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 864791189650931766) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211543) (lf 140749837656120) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 8781325793804024987656) (lf 10134560903)) (node (lf 125906229502117) (lf 7527046280379342618640) (lf 1153029269094957112) (lf 125906229502117)) (node (lf 12953559213) (lf 7527046293573482151976) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 698134917183275016) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 734173610880778264) (lf 107761535320076) (lf 112710479126669)) (node (lf 15772000427) (lf 6420241640352802766872) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 138003205963790) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 94568939421740) (lf 972867689397911572) (lf 29139004497941)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 1679505) (lf 900815591307804718) (lf 1679505) (lf 1679505)) (node (lf 7986815033) (lf 16846274670) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507029) (lf 123158389325908) (lf 17181491270) (lf 119307280507029)) (node (lf 35737953558553) (lf 6420241643651337650206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 12214730806) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 140754334285892) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1062977065811017832) (lf 1138823)) (node (lf 1269899) (lf 1015843) (lf 9002758795676143108132) (lf 1269899)) (node (lf 101717107875993) (lf 7896017198347805163550) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369885) (lf 123158187999296) (lf 8389369885) (lf 8389369885))) (node (node (lf 84122371432583) (lf 3244399) (lf 1153011673687425032) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 7084369458605781860368) (lf 1098997069488488516) (lf 8486322024707362447522)) (node (lf 141300197728441) (lf 810740300225347624) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196810) (lf 878297595318222876) (lf 1153052355886694412) (lf 9961448981879765196810)) (node (lf 1062952877763625100) (lf 864774696976515096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 900814489111822380) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 1130512368053829652) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733705035423876) (lf 864790095440904244) (lf 6789149499130388987926) (lf 810733705035423876)) (node (lf 134702322573461) (lf 819740899725983772) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 819754096549871668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3187075) (lf 1107975678689460260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 140753461534830) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 7379400270195359711248) (lf 9003056033251550101540) (lf 10551960982613777399822)) (node (lf 1564861) (lf 864777998195752990) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 13422690376) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454313395251101828) (lf 3473789) (lf 8781541966586139164680) (lf 7379454313395251101828)) (node (lf 2751766537) (lf 918813497142902800) (lf 9003074066341757288518) (lf 2751766537)) (node (lf 1613893) (lf 900812291967615016) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 747682759690207244) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 134149948997646) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1008889886931681304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551710733) (lf 117659287601196) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 1130504671606538262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 105564055699520) (lf 17181212708) (lf 118208171548823)) (node (lf 31339772796951) (lf 109961632350236) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 1008905279020630068) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 140754334040102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3457357) (lf 9002650693891923230728) (lf 1105927)) (node (lf 29140078370853) (lf 7379454313390888255504) (lf 8707755006783841157158) (lf 29140078370853)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 917588) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 89619862028304) (lf 1153052355618258952) (lf 42334217805837)) (node (lf 128105521160357) (lf 85772107743256) (lf 140753998905462) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 92367299149864) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608430249) (lf 698139315632504846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3422740499) (lf 92369916493864) (lf 140751985033230) (lf 3422740499)) (node (lf 7583834157) (lf 6346436651858344083484) (lf 7583834157) (lf 7583834157)) (node (lf 1663175) (lf 819750798014988334) (lf 1663175) (lf 1663175)) (node (lf 7986667575) (lf 16845832248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 112161125466188) (lf 17181376568) (lf 1253401)) (node (lf 135801968320663) (lf 10469900316) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866572952) (lf 105565330604086) (lf 123159866572952) (lf 123159866572952)) (node (lf 3424537) (lf 118760410406980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 107761266884616) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 94567664025616) (lf 1062968271664152632) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 774711502401011752) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 698139315229851656) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 810737553325326360) (lf 129751768203276) (lf 112711552835717)) (node (lf 7315234859) (lf 94568200896536) (lf 7315234859) (lf 7315234859)) (node (lf 1477237857281671176) (lf 810742499248603180) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930605) (lf 1071941932995690510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190509573) (lf 94568939749420) (lf 972886381095862292) (lf 46731190509573)) (node (lf 16308920467) (lf 774704906136551452) (lf 16308920467) (lf 16308920467)) (node (lf 15101173961) (lf 918829989012013102) (lf 15101173961) (lf 15101173961)) (node (lf 206716105719864) (lf 2097307) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 101715094446217) (lf 13087244372) (lf 16376332404) (lf 101715094446217)) (node (lf 3825655833) (lf 774706002963824670) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 900825486107148352) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 1130531063107223622) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1099005862830047336) (lf 1204363)) (node (lf 10478164998020038606860) (lf 5756068777307456864272) (lf 9002839860469435924516) (lf 10478164998020038606860)) (node (lf 106115288604825) (lf 98966650126366) (lf 106115288604825) (lf 106115288604825)) (node (lf 123160135041180) (lf 918844280784126024) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110511187370119) (lf 3482023) (lf 972868788104249352) (lf 110511187370119)) (node (lf 1384489) (lf 819734305340571664) (lf 1153049061109858372) (lf 1384489)) (node (lf 140750441922748) (lf 819747498674798632) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 1071941932593037320) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 900827138327379996) (lf 7305586271203111387150) (lf 9731956875)) (node (lf 3154436111) (lf 8265042148516679974936) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211053) (lf 1130531059751780372) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 1108004265656238102) (lf 47830836387863)) (node (lf 134702591025317) (lf 7379562406379015110684) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 864790090139303988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 891803996086911014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 140754334695542) (lf 4630814725)) (node (lf 999903581552459926) (lf 85771570872336) (lf 1153055656032239652) (lf 999903581552459926)) (node (lf 2056381) (lf 900806795214782494) (lf 2056381) (lf 2056381)) (node (lf 23623114846) (lf 117661435084876) (lf 23623114846) (lf 23623114846))) (node (node (lf 1138699) (lf 107214463729699) (lf 1044953869933412360) (lf 1138699)) (node (lf 57727112224777) (lf 9664364560) (lf 1153055658313941062) (lf 57727112224777)) (node (lf 46734412128261) (lf 8265060171711282511912) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 891797947766325260) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 10940039198) (lf 7231871352502177021966) (lf 9346855575561)) (node (lf 3154485265) (lf 10201563160) (lf 3154485265) (lf 3154485265)) (node (lf 12249124504285601153092) (lf 94566322405420) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389566549) (lf 1130512368188047382) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 12886237248) (lf 14496874534) (lf 100615985488019)) (node (lf 65424633258023) (lf 918820094212669468) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 117659824472116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 1130512370469748792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 6051198663690790535176) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 756683909751963664) (lf 1098997067475222566) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 86869741010974) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 123159664394326) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 107212048302096) (lf 78074720927756) (lf 95117487743115)) (node (lf 1044936279962468516) (lf 6715326495137909162008) (lf 1153055660595642472) (lf 1044936279962468516)) (node (lf 14430052551) (lf 7084333445201925619756) (lf 14430052551) (lf 14430052551)) (node (lf 1049465172316979368) (lf 738675560569667598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 91269397528596) (lf 14161191059)) (node (lf 7583637521) (lf 7527028272577902870556) (lf 7583637521) (lf 7583637521)) (node (lf 1958087) (lf 864786791604420654) (lf 1958087) (lf 1958087)) (node (lf 135805928259798) (lf 16845946950) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759285257) (lf 1008918479804039244) (lf 129755526299716) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 6715371534432717832222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 918834387863830582) (lf 778315) (lf 778315)) (node (lf 3473693) (lf 1062957274601717828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 129751499767816) (lf 13356032135)) (node (lf 30239724216359) (lf 783705505637187600) (lf 8707908139066776682552) (lf 30239724216359)) (node (lf 4362592287) (lf 7084333443002902364200) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 16845438984) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 900827138058944536) (lf 972867688861040652) (lf 7527046280383705464964)) (node (lf 7315234829) (lf 783709905562746904) (lf 7315234829) (lf 7315234829)) (node (lf 110514274869385) (lf 819749695819005996) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 1130538755930636302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657363) (lf 13087637548) (lf 1098997066267262996) (lf 86321931657363)) (node (lf 31339638464533) (lf 8264925057125391384604) (lf 31339638464533) (lf 31339638464533)) (node (lf 123158994157712) (lf 95665833803822) (lf 123158994157712) (lf 123158994157712)) (node (lf 2056427) (lf 828752501791981604) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 14362632278) (lf 134155988795496) (lf 828746454143238280)) (node (lf 31339638497305) (lf 94568603549726) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 8265060184905422045248) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 1130534361642156102) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 127557845606504) (lf 90119)) (node (lf 972878684850651272) (lf 15033983072) (lf 17181818990) (lf 972878684850651272)) (node (lf 4362543129) (lf 8264925058224903012382) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 105560633147456) (lf 8389402717) (lf 8389402717))) (node (node (lf 40134926016521) (lf 3342697) (lf 6789140484234552836104) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 6715425569931664982032) (lf 1153055657374416952) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 783718701655769128) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 1130504670667014152) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204107) (lf 107212585173016) (lf 972878683977482252) (lf 17043571204107)) (node (lf 130304812884133) (lf 7379508360984463310872) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 7527136367765052981292) (lf 119310502125705) (lf 119310502125705)) (node (lf 1067481769849749676) (lf 1130493676355878932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 95668451049518) (lf 107762206408726) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1008901982364893230) (lf 16309182611) (lf 16309182611)) (node (lf 2105568) (lf 118758262923300) (lf 2105568) (lf 2105568)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1071986464089030764) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 6715299469142098378768) (lf 8781541981979301953572) (lf 990895282651873428)) (node (lf 864792845361676440) (lf 100066161770526) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101321431) (lf 109958679658568) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261111941) (lf 3539321) (lf 8707691939896383438856) (lf 110512261111941)) (node (lf 3825541159) (lf 8265006115321614434320) (lf 1062968272603676742) (lf 3825541159)) (node (lf 581699) (lf 864783493069537320) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 140754333794312) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671497359) (lf 107212853706780) (lf 101164599672846) (lf 10671497359)) (node (lf 131403384971431) (lf 112160387203096) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679563) (lf 918828890305691692) (lf 1679563) (lf 1679563)) (node (lf 7852679219) (lf 1107970730417373204) (lf 7852679219) (lf 7852679219))) (node (node (lf 47832447049751) (lf 900827140072210486) (lf 107763145932836) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 864776898684125212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 900818889037381684) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 1130531060959739942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 78074452492296) (lf 10000375941)) (node (lf 352291) (lf 8264852992934283558928) (lf 7305793449980110340134) (lf 352291)) (node (lf 1466539) (lf 112160789856286) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 13691224140) (lf 17248821469) (lf 17248821469))) (node (node (lf 7453250302387237781643) (lf 878296495001272336) (lf 8707908112678497615880) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 9664593936) (lf 140753059381352) (lf 101716168335525)) (node (lf 918844288368394372) (lf 11274977320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1130531059214909452) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 1153029266276384782) (lf 79724190736521)) (node (lf 4362461201) (lf 7379409283991684235292) (lf 4362461201) (lf 4362461201)) (node (lf 15906480325) (lf 8264952088618760306734) (lf 15906480325) (lf 15906480325)) (node (lf 134706416615604) (lf 1130534358420930582) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782210711) (lf 109956800512067) (lf 17181229094) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 10469670940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509721) (lf 12080611380) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 1130534360702631992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 82472499068936) (lf 4764917767)) (node (lf 99517145063557) (lf 6715389541134645952528) (lf 1153051258119880742) (lf 99517145063557)) (node (lf 8389107757) (lf 6715389554328785485864) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 15033303136) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 13087408144) (lf 90169349013516) (lf 95117487743109)) (node (lf 3154485291) (lf 7084306412609045069848) (lf 1153056760509939822) (lf 3154485291)) (node (lf 1646665) (lf 783720900679024684) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 918828887084204067) (lf 129752305074196) (lf 15944596496403)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 7527172397661583638574) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1112522164304265398) (lf 15838961772) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261038683667202056) (lf 112163273277516) (lf 14497136710) (lf 1261038683667202056)) (node (lf 31339772813337) (lf 756691606333358110) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 1008906379606097974) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 1130537660042870852) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 138004682965102) (lf 1204357)) (node (lf 1286299) (lf 1335408) (lf 7231871364596804927524) (lf 1286299)) (node (lf 101717107974297) (lf 6715425577628246376478) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 117660629778496) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 8707601867903835865096) (lf 79791760605869319544422404)) (node (lf 127004935774343) (lf 8264952072126085890064) (lf 1044953873959944260) (lf 127004935774343)) (node (lf 1581121) (lf 7379508369780556333096) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 756694358065217564) (lf 1044953870201847820) (lf 25840603750407)) (node (lf 1062944631225090188) (lf 7084369463003828371480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490495625) (lf 864785694777147436) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1130504671472320532) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035423890) (lf 107214061568046) (lf 129752439291926) (lf 810733705035423890)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 11677958190) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248813248) (lf 1071946881670430756) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 140754334613612) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 6346382602065745772560) (lf 1062968270321975332) (lf 10551816850382935736334)) (node (lf 516147) (lf 7896071241543333707806) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1008916275210747976) (lf 14967038111) (lf 14967038111))) (node (node (lf 110512261243017) (lf 3391869) (lf 1153029265873731592) (lf 110512261243017)) (node (lf 57728185999399) (lf 7527172381168909221904) (lf 140751985492038) (lf 57728185999399)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 698140415009931276) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 756694358199435294) (lf 127552879132686) (lf 11745222795)) (node (lf 1071961176664260774) (lf 963853890657894424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772246155) (lf 11543412780) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 738675561106538518) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 900825483422728227) (lf 129753378816036) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 8265042150715703230492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 918833287546896436) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227913) (lf 1098969578946330662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 972855593964519432) (lf 13221666949)) (node (lf 1400995) (lf 6420223621556246741008) (lf 9076680881059448520742) (lf 1400995)) (node (lf 2056363) (lf 10603888670) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 123153624596564) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 900809545336029200) (lf 1153051256106614792) (lf 42333143965709)) (node (lf 128105521160359) (lf 7084252369413516525592) (lf 140753462034542) (lf 128105521160359)) (node (lf 1630279) (lf 1008898683024703528) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1098963530625744908) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724123619464) (lf 918826693899681832) (lf 1153030365788028942) (lf 79724123619464)) (node (lf 3020234769) (lf 711654510547943452) (lf 3020234769) (lf 3020234769)) (node (lf 15906480269) (lf 7896026214343152943150) (lf 15906480269) (lf 15906480269)) (node (lf 16443539636) (lf 11141341222) (lf 16443539636) (lf 16443539636))) (node (node (lf 7896026202252887867526) (lf 13422362691) (lf 127555697705016) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 1008892085954936860) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687640) (lf 8265006136212335362102) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277079) (lf 140754334187576) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 90169080578056) (lf 11208302727)) (node (lf 125906229436549) (lf 774698306382430224) (lf 972886383511781432) (lf 125906229436549)) (node (lf 12953559197) (lf 774711500521963560) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1130480481410842632) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 756694357796782104) (lf 108861046964236) (lf 112711552868493)) (node (lf 11745452171) (lf 7527046284777389129752) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 810742496564248620) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1044920335231418382) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 107213927120940) (lf 972868788909555732) (lf 46731190542357)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 1843401) (lf 109962840309806) (lf 1843401) (lf 1843401)) (node (lf 7852597305) (lf 16375832692) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 13087146068) (lf 15571026024) (lf 101715094462601)) (node (lf 4362543159) (lf 6715389548831227346974) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 12214829110) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 118760544624710) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1130533264412213352) (lf 1204359)) (node (lf 1286173) (lf 1335420) (lf 1153012775078117412) (lf 1286173)) (node (lf 106115288703145) (lf 8264952079822667284510) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 105561438683200) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454791) (lf 3285391) (lf 6789149491433807593480) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 7379517363785671557136) (lf 140751985475652) (lf 8486285992611741450374)) (node (lf 106115624304824) (lf 98967321215016) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 810737553593761820) (lf 81373390077966) (lf 9961448981879765196806)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 8265042159511796252716) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 118757658886164) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 900827139937992756) (lf 7305658333195195957270) (lf 1237015)) (node (lf 103916265447589) (lf 8264961085922410414108) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 100067638165556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3195139) (lf 1130504672680280102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 140754334629998) (lf 4630618117)) (node (lf 105014031999119) (lf 702640712344371216) (lf 1153049058962374692) (lf 105014031999119)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 193520556818524) (lf 13422788680) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454317793297612932) (lf 3506557) (lf 9002902895471056437256) (lf 7379454317793297612932)) (node (lf 7046766629) (lf 112159850332176) (lf 1153051260267364422) (lf 7046766629)) (node (lf 46734412161093) (lf 900812292772921384) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1130494775330652172) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 89620801552414) (lf 17181032462) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 1008889887736987672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 1008900882047959084) (lf 59929625468997) (lf 59929625468997)) (node (lf 2007157) (lf 882790749182656534) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 105561438289955) (lf 101166210285606) (lf 100615582834823)) (node (lf 31339772698647) (lf 918820091528314908) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 98963563380788) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 882806692436803640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 9076437670186895654920) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 7527028265980833103888) (lf 8781541983078813581350) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 1008893185466564638) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1015892) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 107212048072720) (lf 9076897037348888281096) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 1153051262549065832) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 11275206696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474212521) (lf 698140415144149006) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82814444134824463330082835) (lf 11275624488) (lf 1153051256509267982) (lf 82814444134824463330082835)) (node (lf 7583670289) (lf 6420223628153316507676) (lf 7583670289) (lf 7583670289)) (node (lf 1958091) (lf 100067235512366) (lf 1958091) (lf 1958091)) (node (lf 65427854778423) (lf 13154607172) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 13745439023113) (lf 112155823800387) (lf 108864805060676) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 10469998620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 900819988549009462) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 138003206406212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 108860778528776) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 7084333429808762830864) (lf 1098997068683182136) (lf 8412526037914533249156)) (node (lf 1564735) (lf 774711503206318120) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1130484879457419272) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 878300893584719896) (lf 130851279847436) (lf 112711552966797)) (node (lf 4094009381) (lf 6715398552731947221016) (lf 4094009381) (lf 4094009381)) (node (lf 13490512069) (lf 98967589650476) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 1130534357884059662) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 94566322036780) (lf 8707754996888236507156) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 94568469331996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758963857) (lf 112161863598126) (lf 13758963857) (lf 13758963857)) (node (lf 206715971502136) (lf 2097403) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 119307280490633) (lf 1335380) (lf 16510550134) (lf 119307280490633)) (node (lf 35737953542185) (lf 7895981169550786134046) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 900825486912454720) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 1062958374113345606) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1108013062084804712) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 5829855753602429288464) (lf 1153022670682914852) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 7084369466302363254814) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826911) (lf 8265060189303468556360) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3252619) (lf 8560036922513145774088) (lf 84122371432581)) (node (lf 2751782949) (lf 100065222246416) (lf 1153051260133146692) (lf 2751782949)) (node (lf 140750441922744) (lf 819747499480105000) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 1130534357481406472) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 89620667334684) (lf 9076473702282449567758) (lf 87420906365063)) (node (lf 7449468967) (lf 900803496679899160) (lf 7449468967) (lf 7449468967)) (node (lf 8560262138234951729288) (lf 918828887621337132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211049) (lf 1062934734143586324) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447000599) (lf 98966986162228) (lf 140751985098774) (lf 47832447000599)) (node (lf 134702591025301) (lf 7527136358968959959068) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 8265006135112823734324) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1130512369261789222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 76974940848136) (lf 9463472261)) (node (lf 999903581552459918) (lf 6198817656675055681552) (lf 972878685722312742) (lf 999903581552459918)) (node (lf 1564851) (lf 109961766567966) (lf 1564851) (lf 1564851)) (node (lf 23623114844) (lf 1008918474234003532) (lf 23623114844) (lf 23623114844))) (node (node (lf 1006739467) (lf 123158389325859) (lf 1062968268442927112) (lf 1006739467)) (node (lf 3825541129) (lf 117657408552976) (lf 1153056757825585222) (lf 3825541129)) (node (lf 97926681079912863791333380) (lf 918826691282436136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130512367516958732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 10603749406) (lf 7305658328797149446158) (lf 1140973581)) (node (lf 7583686701) (lf 6198817663272125448220) (lf 7583686701) (lf 7583686701)) (node (lf 12249052438445024641036) (lf 11543642156) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389566517) (lf 138003206029334) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 12885450816) (lf 127554489745446) (lf 118208171532435)) (node (lf 65424633159703) (lf 112160655638556) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1008905280899776564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 138003206307896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 6124985639985762959368) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 756683910557270032) (lf 1108004266729979942) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 10604118046) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 117656066588758) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 89619862355984) (lf 81373255860236) (lf 112709673787531)) (node (lf 1044928033423917192) (lf 711652311524687896) (lf 1153056760107286632) (lf 1044928033423917192)) (node (lf 15503909063) (lf 7379481350381815316524) (lf 15503909063) (lf 15503909063)) (node (lf 1049465172316979368) (lf 747682759824424974) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 810742501865848876) (lf 107762072190996) (lf 12013723795)) (node (lf 7583834129) (lf 756690504942682140) (lf 7583834129) (lf 7583834129)) (node (lf 1630351) (lf 8265006131814288850990) (lf 1630351) (lf 1630351)) (node (lf 135805928259766) (lf 1769627) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330428896601853558792) (lf 112161125695564) (lf 130855037943876) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 7084306415907579953182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 112162400469046) (lf 680011) (lf 680011)) (node (lf 3490077) (lf 1130533261996294212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 130851011411976) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 8264925050528321617936) (lf 9003056044246666379320) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 7379481348182792060968) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 738675560167014408) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 918817891968114712) (lf 9002749775282748817420) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 783709906368053272) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 7896026213243641315372) (lf 14564270279) (lf 14564270279)) (node (lf 130307900154029) (lf 698140415546802196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 9003056024455457079316) (lf 99516071190675)) (node (lf 64325255864357) (lf 783712104586002460) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 11677630510) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347548) (lf 1130504672546062372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972861642219094152) (lf 14362001475) (lf 17181769832) (lf 972861642219094152)) (node (lf 3825639465) (lf 6641611579735509680158) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956932425629850) (lf 918839885421969472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309863) (lf 1098987171132375110) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 138004280311912) (lf 77978150488493595035746308)) (node (lf 237595) (lf 10939760752) (lf 17181868148) (lf 237595)) (node (lf 3825541145) (lf 783713204097630238) (lf 3825541145) (lf 3825541145)) (node (lf 6510321693) (lf 105561438453824) (lf 6510321693) (lf 6510321693))) (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 7305649318299359805448) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 7084360451406527102992) (lf 1153056756886061112) (lf 100617059377319)) (node (lf 12819292335) (lf 783718702461075496) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 882790748243132424) (lf 15906709733) (lf 15906709733))) (node (node (lf 25839664226315) (lf 89620399226904) (lf 8707691942095406694412) (lf 25839664226315)) (node (lf 130303739076749) (lf 7896017195049270280216) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7896071249239915102252) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833036972) (lf 747682760227078164) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516339626117) (lf 95665028186147) (lf 108861718052886) (lf 99516339626117)) (node (lf 93091568007182266614972436) (lf 7527082315773431414812) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1089988771729391762) (lf 123156980039726) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105536) (lf 1044925283906158628) (lf 2105536) (lf 2105536)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1130534364192292972) (lf 1089541)) (node (lf 990895282651873420) (lf 684626313834856464) (lf 9002902910864219226148) (lf 990895282651873420)) (node (lf 516157) (lf 7379562407478526738462) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 109959484964936) (lf 1843423) (lf 1843423))) (node (node (lf 92919001391241) (lf 3187075) (lf 1153022668803866632) (lf 92919001391241)) (node (lf 2751782921) (lf 864770300809052176) (lf 1071975471858434118) (lf 2751782921)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 698136016963354636) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 10940022812) (lf 107761669537806) (lf 11745239183)) (node (lf 131404458746023) (lf 963853888913047576) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 112161729380396) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 140754333892628) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 100066497790006) (lf 108862657576996) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 900818889842688052) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1062940781927301158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 6051171642093026263048) (lf 11074117765)) (node (lf 417827) (lf 711647914283483152) (lf 972885282792177702) (lf 417827)) (node (lf 1466523) (lf 963857187447930910) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 1008923970718318676) (lf 17248821465) (lf 17248821465))) (node (node (lf 1155085) (lf 783715955024183312) (lf 9003056017858387312648) (lf 1155085)) (node (lf 92919941079177) (lf 9664692240) (lf 1099008065946943596) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 8265105207707556298792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 1062934733606715404) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731956877) (lf 810740302842593320) (lf 972886380693209102) (lf 9731956877)) (node (lf 7583834159) (lf 711654508668895260) (lf 7583834159) (lf 7583834159)) (node (lf 13758931085) (lf 810743597954924590) (lf 13758931085) (lf 13758931085)) (node (lf 16443654324) (lf 1130538756467507222) (lf 16443654324) (lf 16443654324))) (node (node (lf 6715326495144419672198) (lf 109964249923656) (lf 107764488110136) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 963856089681149980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441666201) (lf 7379562420672666271798) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 1130537659237564472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 6124994647185017716744) (lf 4765048839)) (node (lf 125906229469349) (lf 7084324422609508073488) (lf 1153052357631524902) (lf 125906229469349)) (node (lf 8389107741) (lf 7084324435803647606824) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 15033401440) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 734172511369134104) (lf 91268860657676) (lf 112709673787525)) (node (lf 11745468587) (lf 8264898033328603856920) (lf 1153056760912593012) (lf 11745468587)) (node (lf 57729259987013) (lf 783720901484331052) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1130512367651176462) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 918828892922937388) (lf 134150351650836) (lf 29139004465171)) (node (lf 92487031301390908245950482) (lf 6641602571436743295004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679561) (lf 8265042160611307880494) (lf 1679561) (lf 1679561)) (node (lf 7986913385) (lf 16846258284) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 13690830915) (lf 127556637229126) (lf 84122774184073)) (node (lf 3825655861) (lf 756691607138664478) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1008906380411404342) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 1107993270875504708) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 138005085618292) (lf 1335429)) (node (lf 1302683) (lf 917571) (lf 7305658340891777351716) (lf 1302683)) (node (lf 106115288719529) (lf 7084360459103108497438) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 1008911877164236864) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869320014209030) (lf 3342701) (lf 8781388844198808289288) (lf 79791760605869320014209030)) (node (lf 100617059360903) (lf 810727106085814288) (lf 1062968272469459012) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 810740297540993064) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 118757658787848) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 774708756574732316) (lf 1062968268711362572) (lf 81604190059559036492267526)) (node (lf 1062952877763674252) (lf 8264961083723387158552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 105564659515436) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503521126143666995246) (lf 882790749048438804) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810731505810817156) (lf 11677319203) (lf 17181098006) (lf 810731505810817156)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879316) (lf 7084369478396991160372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248813248) (lf 1098968479434702884) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1130537662861443182) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 6420169578360718196752) (lf 1098997067341004836) (lf 10551960965571011592206)) (node (lf 1007679) (lf 8265006123018195828766) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 1008916276016054344) (lf 1826975) (lf 1826975))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 972886380290555912) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 109960827043856) (lf 9003056051943247773766) (lf 57727112241161)) (node (lf 1663171) (lf 900812290088566824) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 10403020812) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 129751902421006) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 963853891463200792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 963864885774172204) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1130494776001740822) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 900827140743299136) (lf 134151425392676) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 900805694897848348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 918833288352202804) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 1130537658029604902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 8707502788712033533960) (lf 13221798021)) (node (lf 1466531) (lf 6715371526736136437776) (lf 1153029267886997542) (lf 1466531)) (node (lf 2056347) (lf 963857189192777758) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 15033172052) (lf 843843) (lf 843843))) (node (node (lf 42334217707533) (lf 900827137522073616) (lf 9003083039456151584776) (lf 42334217707533)) (node (lf 128104447402121) (lf 7379400274593406222360) (lf 1108019663248212084) (lf 128104447402121)) (node (lf 47833655336967) (lf 1008898683830009896) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047028777) (lf 1130537656284774412) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1062968268845580302) (lf 1204243)) (node (lf 7583670313) (lf 711654511353249820) (lf 7583670313) (lf 7583670313)) (node (lf 130305886822541) (lf 8264961095818015064110) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 16845684774) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 13423370312) (lf 129754720993336) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 123155772080156) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374549144) (lf 864791191529979958) (lf 119311374549144) (lf 119311374549144)) (node (lf 3375385) (lf 891820488761327684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 91268592222216) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 774698308261478416) (lf 1153030368606601272) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 7895981175048344272936) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 698136016694919176) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 14496661516) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 774702704428941336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477237857281687620) (lf 8264952087519248678956) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68726792478797) (lf 1130531059349127182) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801155093) (lf 94568939651116) (lf 9002839851673342902292) (lf 46732801155093)) (node (lf 12282388627) (lf 774704903452196892) (lf 12282388627) (lf 12282388627)) (node (lf 1646737) (lf 918829987132964910) (lf 1646737) (lf 1646737)) (node (lf 1693418338862825528) (lf 16846323828) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119307280507017) (lf 10939760724) (lf 15839461484) (lf 119307280507017)) (node (lf 31339772715033) (lf 7084324430306089467934) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 7527172407557188288576) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 138003206422598) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1071984265065775208) (lf 1335431)) (node (lf 10478164980977407000588) (lf 1015875) (lf 8560118002699601379364) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 810734801861902366) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 12885819456) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499207) (lf 3309935) (lf 7231871349203642138632) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 819734302656217104) (lf 8707908145663846449220) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 7084369471799921393704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1062934733338279944) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 864780749122306076) (lf 82472901722126) (lf 87420906365067)) (node (lf 3154468903) (lf 105563317338136) (lf 3154468903) (lf 3154468903)) (node (lf 14564270217) (lf 900814490990870572) (lf 14564270217) (lf 14564270217)) (node (lf 131407344877742) (lf 138003206012948) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140551) (lf 98966985932852) (lf 9076626829067826954262) (lf 17044108140551)) (node (lf 103916265447573) (lf 819740902410338332) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7379562419573154644020) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 882796796832153638) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1130538762775740532) (lf 2483200005)) (node (lf 855771350710796430) (lf 702640714223419408) (lf 1153051257985663012) (lf 855771350710796430)) (node (lf 1548459) (lf 900806792530427934) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 112158508220492) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454317793767399558) (lf 3539325) (lf 9076689871766028861448) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 1008885487811330064) (lf 1153052359779008582) (lf 31338833158153)) (node (lf 42336097181701) (lf 109962437656616) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 89620801781790) (lf 7305649321597894688782) (lf 6420178585566483398790)) (node (lf 3154485289) (lf 123155503644696) (lf 3154485289) (lf 3154485289)) (node (lf 59928551661581) (lf 1008900882853265452) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566579) (lf 1130511268676403222) (lf 8389566579) (lf 8389566579))) (node (node (lf 118207768879239) (lf 105564056027200) (lf 107763280150566) (lf 118207768879239)) (node (lf 65424767508519) (lf 8265060165114212745244) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 98964368687156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 1130511270958104632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1152999579059339272) (lf 1543577607)) (node (lf 88255274414894044227608610) (lf 756683907872915472) (lf 1153030367398641702) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 1008893186271871006) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 1008923971792142422) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 1008913528579162128) (lf 1153055654153191432) (lf 81000834017446539126980612)) (node (lf 128105521160329) (lf 6420178589958019465240) (lf 1153052362060709992) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 11275305000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 1130485979371716622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10134659219) (lf 13087604776) (lf 1153052356020912142) (lf 10134659219)) (node (lf 4362412049) (lf 6641584557038233780252) (lf 4362412049) (lf 4362412049)) (node (lf 1663119) (lf 7379562416274619760686) (lf 1663119) (lf 1663119)) (node (lf 135805995245751) (lf 16845930564) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301653) (lf 112163272949836) (lf 14497120324) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 6346436652957855711262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 109963377180726) (lf 761939) (lf 761939)) (node (lf 3391773) (lf 1044942876092203076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 14496628744) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 7379481334988652527632) (lf 1108004267937939512) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 94569274638376) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1130485978969063432) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 134149814779916) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 783709903683698712) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125765) (lf 7084369473998944649260) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 1098963530759962638) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 83417800140907063963435012) (lf 107213927448620) (lf 1044953870738718740) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 6641611578635998052380) (lf 1482805) (lf 1482805)) (node (lf 15101173905) (lf 1008901980485746734) (lf 15101173905) (lf 15101173905)) (node (lf 1024123) (lf 747687708499165220) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007061) (lf 688195) (lf 2097368) (lf 119309428007061)) (node (lf 35737953542169) (lf 774706004842872862) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 109964048269376) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 1130533262130511942) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1130538761970434152) (lf 1597579)) (node (lf 103914386137229) (lf 6198790635077291409424) (lf 1153029267752779812) (lf 103914386137229)) (node (lf 864792845495992472) (lf 8264961087021922041886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338135) (lf 918844282663174216) (lf 6510338135) (lf 6510338135))) (node (node (lf 92918464454789) (lf 3424633) (lf 9002758780282980319240) (lf 92918464454789)) (node (lf 31338833174565) (lf 7379562399781945344016) (lf 1153052359644790852) (lf 31338833174565)) (node (lf 140750441906360) (lf 100066832859176) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 85767544659996) (lf 1153003977508569102) (lf 96216999387271)) (node (lf 7449600047) (lf 109961363914776) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 7896125292435443646508) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 1071941933398343700) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650327059) (lf 98966986260532) (lf 1153052356557783062) (lf 30238650327059)) (node (lf 103915996881045) (lf 864776895999770652) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415315) (lf 864790092823658548) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 118758397141030) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 8707493781512778776584) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8560118003799113007142) (lf 8191210140077751713934)) (node (lf 1564843) (lf 918821191039942686) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 1008918475039309900) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 878285499884830736) (lf 1071975467697684488) (lf 9597722763)) (node (lf 7046897705) (lf 1008885488885170192) (lf 1062977069904658536) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 112161460944936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 118757658820620) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 13087522846) (lf 972868788506902542) (lf 1140973577)) (node (lf 4362461225) (lf 6346391615862070296604) (lf 4362461225) (lf 4362461225)) (node (lf 12249124504285601153036) (lf 11543740460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852433461) (lf 1044920335768289302) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 13087801408) (lf 129753513033766) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 1008892084881096732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 123157382692916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457297) (lf 1044936279022436408) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 7305577260705321746440) (lf 2617368583)) (node (lf 99517413531813) (lf 92368640737296) (lf 9003056034351061729318) (lf 99517413531813)) (node (lf 4094074909) (lf 10604216350) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 14362214486) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 107212048400400) (lf 972858892767887372) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 711652312329994264) (lf 1153052362329145452) (lf 8560118005452542083208)) (node (lf 14430036103) (lf 7527055302971760164908) (lf 14430036103) (lf 14430036103)) (node (lf 128108541313192) (lf 1130494775464869902) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 108861583835156) (lf 14161207443)) (node (lf 11215908652483279650832) (lf 8264898035527627112476) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1958111) (lf 864786793483468846) (lf 1958111) (lf 1958111)) (node (lf 135805928128694) (lf 2056408) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1261038683667218452) (lf 112163273179212) (lf 134153572876356) (lf 1261038683667218452)) (node (lf 9076653868811560468630) (lf 7527028273677414498334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 100063880314934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522845) (lf 1071964473856475204) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3178857) (lf 134149546344456) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 783705507516235792) (lf 1153049060304551992) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 7527055300772736909352) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 747682759421771784) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 89620398899224) (lf 1153011673955860492) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 95667712540696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 8264961094718503436332) (lf 15638012103) (lf 15638012103)) (node (lf 130307497500845) (lf 10403086356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 864786796906020910) (lf 1153055654958497812) (lf 99516339626131)) (node (lf 64325255864341) (lf 783712105391308828) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 963865985285799982) (lf 5839167571) (lf 5839167571)) (node (lf 14020088513050675216444) (lf 882795697320525860) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 972878684850667668) (lf 14362894422) (lf 134156257230956) (lf 972878684850667668)) (node (lf 3825639449) (lf 6715398556030482104350) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 112163071557696) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 1130537660177088582) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p35162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13229eec24303b20ed49ee808ea8b30c6c14054578762165c3b05455904a211c9f45453808a0402a28d36b108116fe2df87fea89f21a43fe544d8d6e4d0ca25c6670e2d16962d285a18b4217f2a24d3b910fd511e18e8280a88b199c3a145bf904a211c26a45bd8b7a17ac2df54438e4e1a5433854418ba6136c2e6543f8d2a4f2a983c4ab260d50f61de87faa8771aa42cc84d68f5f21a43d7543983de01ac05a43dd8d7a01bc27143db87b610f41ee5437807a0514a0254358d121b729d7c241275d1fee12187faa86707340e5800d024a02c2a18c7f90f7b22743de542f8cda1984a16c5a909c550ae0068009038d225600481c88ff71a8403182828f9b069c3fd88950f990ebe16b851b016d0eae1d7843507554da603d9368a853142c34586d6a84f116c22a845719e5073e8e581db22c1072e0e780150395509690391b3070245a2a11c249008e09ba3a6c40708062c0a3a3c74d0cb21d1a385c01b01c24c42383c70b0cae1c1aa10c5170c91200644d8800a83f1cf439f8e06a83b1a6413b541b8dca1c5aa0cc0bf01ed08f621c84330c5208f2a0bc12b00490a66244848b0531505624383d4a82719bc012540d82ae0722882d40d2209504632a940f8cae1c5a442c82511095036888876d22191e4e3c9887e84b3090401982fd04b1502e0ab818ea81302fc09b54078c5617f2a02c0bf01f51d8e39387488ebf1d7c3308762a647083c99185fca807092ca00c6bf053108ee317823aa7ff10dc21f849a904710c441888229033228440c53fd8ea62c429fdc30b06260ba407c537589164dd29fcc75d0eb60f4c2dc53f7879e16e2113c20d044d4fd605f80f8a7e7084c10680f8a7e309341748024a79f016c9e753efa5e6106c0c453ed876e0a0a9f5c483092920fe3d487938f2620fc26a53e98d5a135625284d4898712ac2615277a59e1db493b53e7894a019c26b53e580b2019c85a53e386d21142938c76924e14f8621c844b06114f7e12586bb0ce14f7614193dba6061ea29ecc15f0b42161a9ebd3d7151e1cec54553d78e7a1cfc55c53d581161fae3f593d391521eaa403c89d100d4f463688281260621fa401c8a710054f3e25284d5011620fc45387a89e473f1c1bd8f22a79b22c442dc8a110b54f2e2558511008613229e4c6710ef21cb42fe53c78a1e1b5a9e2c6af0db14f0e20283f31b9d4f061f984051b8d4efe22c848e913f22c43b887a38f46227a9dec6050ef912f625184bc89a3129426853bb8fd24ee6453883ea76f4edc8de829d23554ede15a82a923414ed61208258a76701ac058477d8eee1df29d8c6af0dad4ebe1bd867b006e096a080c157031503f607e800b02014c262449308a75b082423e819904614eae23286f90f014ea6439887510594e9e107823a893f1804319449d8b36064e43187e4831b063400681928173127c219849c816f02e400480b6a74b013426247978b0615742dc4795800e1e5c3ca47d391421f4a9d1c68b09854e8634682c90db54e7e12583cb059a0a5a9cec67b04b14e0e2569382a737156c898539987b20da40c853978b4e138a9cac6b5052d4e4e1b88450a4bb1dac92e539186d20f5a9c6c4ab27194e3e2558249009e00929c6c4cb0ace13223e2c8a90f89224645388908ab3154c2ac85af0bf94e2e77a8ef30bf94e269c28880a70f1a6402784c6907721a441d538591521faa9c1c5a909fa138a3f9c5a70ec11e863d087f2818b084c062537b819a033c5b847e78aba156c19847a78fce18e43d388768fc34dec3f053818d7e0a5a9bfc24b05314df60ae81c68fbb185c3ee537b917221aa9bcc2e706614dde9b28638a6eb18bc107813504794d8e1069362a6e7092c3608298a6e311b424d536f906e1ede44e87b6a6c308349b0483982f220e43e3c8950f8d222e44e888aa6db1c9c3a148158f4e20529b5c8a910694da6360829690c322e443053678fae21b29b2c8ad10d9218e3d18862a6c718649b0c46d044d4d7e41d88690fe14d762359332a5db1864976535b902222843ec535985ce4c929abc35d068e29da9aac73d08c21dfa9a9c6e50e054d4640888a111614d3e173832ca69b1ac436b534b8caa1d72370d1ed0eda472a36fc6df0caa1b829a4c25323454d1e3d288b4a68b031c3769332a6871adc3ae531d88c64c729a0c8ad26554cfe2358494a657117c995533d8836125299dc41725e14ce62228334a66f03c41135335849a093c228533385ce0c3a998c76923954c2e3bb930aa65f1d9c8f6532d83fa0e34101532b8eee184c39e877ea6534c54247532790521f5e45787d6a64b097c2378308a647057c11d480f915e203a467c4af096217f2466c8cf119a0092990c57f0b1d4c7e2bf859aa63b184c3798780a6370da498cc2e708de114298bc2070c26086298ac8ad10514c4e238818304494c46113822308e2063a987c36507854c362098202a617184c3bf5309841e06c411d53078d2a1322982c7e92607229c3fa482f8f4e20ba43cc79310f2194a980c1b504054bfe0ab8024a5fb083c11e42df84ca0b7a456c8af11594bee41392f991721f8297bc0c7061d4bd621a83d6a5e71054978c46909294bbe237830aa5db083407a87dd88e6089a3d2c7a50fb908961068224a5d7081c303845904314ba6104862108f608c231ec0ad040918ee31e85d50c751bae375844b0bf9) (ReplayFast.packedGroup 6 0xc749fc54fd86521aec9bf53d186524f42a7dc48907b153e62088494a9ef120424b54f58c6e1f04436548180c251bc1909480a9e70da41d243258d7e0a5208ac32508a1044e08a8005022553c632f8700a9df0a9443a54ed890a126a9b7c67d017a00d417d80d726de12f29d5c485275553ae35794e98d0e1b62a73c437044d539634884caa9c74ee49f4489b8dca226aa70c681097d4e76141944f09ad193691e87f90c9a4e72a6fc6792479537618d8280a9b70b3c05a47998f320442a6cc0430d16131aa18c31b2861535e35886dca9ab11b411254d3890a08daa68c489046d533e1b58160a99b0b3c03680b2a7bb4f7490b82a924151e663de8798a8a3514426b54cb8c5208e2a64c06f266d531e3459482a98b14a40624f839f023e0c2fe4c0d87e20ff460654c38c5e08e2a60c79d0ff952fea528679007222049b584bea97b017c18d86a10501529633c86d0a93b513ca2e548d80c2510a9fcd3f927d151ee34884c6a8ef055c9e3545981b20092a21d3e90d5a0c6c9fc543b8c524bf2a19c617044550c6088943105014fe642387ff05014f7615f82a524214f4635d8294800f1f1c00353c78392073424493ab8c5e4bf29cec8930e214d5636084e2a66f1acc271531d8d7e4fe2988c071286549c615593dca4bb0834988523d8d424f4245cc675293922be92e923c8dd71dec37546e18dc247ca454c0552949229e38d947a91430164a2c489b8956510a43ec06728ed21ee252943a90eb019ca4648738ece49c2434c2412739219e3bb93aa90cb1a2c9e34219840e0862116c209045908ce104823290ab186499b47838eee1e0a12bc24104ad0976120825c84ab090412a425b8482096a10dc20704350876103821c842f081c10b44c189461302118c209046108be104822e850b090c142427d848609f226bc4a509ad0a06121828084ff090c13f48538eee4c72418c77726a91dfe3bb877e89b3129426c47818eee1e0240dc83110351f7e41887de909f21d4439482590ea21523eac8750fa91e7e412879e8f6320943d8479d90d21e72422c8691089213644d88529097226c42647bf91361efa410c8a11095204645088108f8322bc3e0479b915e1e6a0aac8af02a9207e457884e8bbf22e42ef48179172205a1b3c8a906cd1ed645487b48f23229c3c8465390fa194a405c87b0ca5177e43285de8f83219c2ef4431904210c23cdc81f08610d9e405836682ab1f040aa40078f36001a3ccc799000d1e463c880068f3b1e74003479f8f3e001aa37c06128dd50be03c942e875f07e41d7545d80ce51721eec4ad07b90a661258298a83b0924a0e42598cfe09629ecc4b127b14fa603393e8a75f0ae49d753a589564e9299fc483267d4e8e25593a2a70701e49c153a18d6a4e823eec20d0fb9058610881608e671de439942ef849a0bba14ac24b05290a4e1258292844308341104223841a088a114c20d045109de124827684eb092413a4271849209c2139c24904e50a461258290898b12ac26244cb8956132a271c4ad09c50dd612783748b0f12c42c3426f849209ba11cc20f047108fe107823e846f083c11b530b88ce4c2a263c4ab098d0f4e03b83d2913b1af444e539f80ee4e7a9b9c07b26e54e1e2559386a977111421f83d6862706a4012430d861a10dc18954b9817a04429e8c2a927a152de28284ad0b4e0f721cbc691072d4c6e243931a8fff20943ff549d857e5272a5ac5e30b6d4f46121831d0e3a4f422dfc69f0b7d4e0634f879287a7092c1e99380a893512436854b38be61702a58c24b079a1afc149470b8c321c2aa32c24b28c952be4368859915e2162a56c24306460a0225fc4a3097d0a0e1218282a95704ec045540180ee092c1e99400a9531a7c26a54a7825a0092a23c243288d52963509458a94719e434e871d0da152860a0808aa8cf1c9c34a9466a8cb1afca3248858f622214368549f910a1ec2a4ec71f0da1525e0f99496a8e74f6c04345b38b6651ca281c0790a05227625680790b6a138a444c8a911111ee645387b891272274449547b85f619f429b947a8f9b016c0ea81510f99526e3fa83608f9b0ef42cc87cd28b952660fa9497807e02d2a4ac71111331ffc4128898a8b71a2ca2d44c989560124264481d9172207421844f98d6613e2a49c46f0759516612182a728b15246393875aa91f1a1c04744d3894a134aa46c3b528b9522e0fa9489807e02c2a2ac06728aa51729b4c24b26d1521e0f380b4a72b092c9ca5455a8aa1ffaa42c6892789520e25584c8a90304443de8842a7db1ac436c4835906a22a403393ec900718ac0ad85b88feb200c3fa547f886e0caaa3ec48107aa10d424a47c9914e1f22a3ac5f30b6d0e5e255804928e90e361cb838d08a102461218090a8f71b8c37d423b84765022a16c151034d140e35984ad0a0650b2a3cc6630cca0092a3bc4a5077a50eca2e944fa89e2112a3ac54f098d13e634584f8a8e716b42fe5397895a1ac42819396a8e31a94388546f8d4a1352a36c1b9040551ae02d84d4852f092c14b54698d161b72a33c39d0e914fb642093e881231aac9f6408f8dca1c12000c08f0002024227cc4f90dad51961e68296a8c7128c01784bea8b712aca2d5445a88a1c02a30c7d70fc54f4e9e98834a8bf090c35583bd0505516e026945aa8bb090c3568282a73f1ad49cf545b8a1e)) (q (ReplayFast.packedGroup 6 0x12b47fa8943059e3a5c2749684ad1323142568ff509563f6c27382b510d2258c4a187f101561ebc74b805b01155a1e2f485fb09561544b439682aa37546c43456878bd217ec255855105f225a44b886f112ed5a1602d957ead07196c25684ab2d060bec4b485371efe09cc1648fd70e3e25c2b41c211041a3ae475d8eb10cfa09cc14d82c5058e0b2475b8e6b1d8600bc276805b0e3e1a7c36888830f5e02340e981db03163aa24adc2110426256c4ac8024ad030be4758567f84960844109967f05360b047358041004a196c139567f842608449c78eb90d3a092cb3e8025095a196c75d827309ce0b1ca358e6aacfb084c108938f1d72009c020804b1cd63aa427694bf0da216244418ecd0f5e1a5cb3d81db1d6e0b14b3b567b811a560c02d8ea72cf3157475d5677873609c2b3ac0d3043559ce143841305c159c6126824b065559be30395c2acdb06f40e18024acd70bb41985669891218b40e293a6accf187c7065665891206c411b56638c5a06cc11c56618c5a06cc9d3565f8912070411b565d8c0e594ab2dc6072ca659669b38638acaf1a54aa4948301e208a2b2ac7a7046552ce31594b30ac9594e23180cb043559463108c34ac5f182c3a0962f0f05585e307959d2c2d4d460c183aa87134d441c443338c56137c2b2432f866610fc197562988e258a2b27c0a705c559363018867a6ee219ab25c287297752ec1965649915a56dab23c617262559160758222901b205c406564389060cb2b20c6bf052558fe30288309c4f1cf4713563d8b060582b1dc483267958e619e8d6cac6f00fc059563588d2105c24c563380e60a42b18c89d26aa0f5ab17c57f2c27584c4584815902a1dd2b16c45d04a60ff41c4562b8a560312b14c1830441589e3498272abaf058caeb562589064ceab11c4632b561d043ef88b72c2d512e330944aac43183c3c0472d8e5a161aabec72f2af95876063961cac3f10a41df4383a6a20e0ab0ec1630441586e143832cac3303ac9b156178df2183c3c156158c1e219a40ac8151149584e42d858e823714ac08d5611851e5052a7cc48129f1583e173960d824e0caab05c8b72b6d582639e95f0ac0f103c24a48a3909e228ab02c36507ce578ab01c47301d208840bd81810126029c9f895e4abfb0394afe560184be0e92affc6b50dad57f606d80248237046c06255fb84be0b62afcc369075157de3489482abeb1d04af14825904a14eaaf9c6170fba089402280df02f60092af8c3652bc71184af1481990321f92af7c6bb052557b630b8224abd311ccaf455eb851e047c195485f8fbe217aaf4c6172b3557960748221061e0c240c095e4abcf0c24af2c69304e9578e1c2881111621dfaaf0c41b0132080aaefc4670c261bb43c055dd83060ea2aedc25f074d576623595b0abaf1cd41d455d581d20882ae9c6250b8a1922713c73f1c4d57462e295cf89be06dc2de55cd8c4e1922ae5c73b0e7a368a18bc31707815726985873b1631571e3058830ab8b18a498455a78916569aae1c16b043157064568830ab7f111418555bd892a56ee21f830aab73182c39d877eab6f1cec98555b58df22f42ad9c85b0b1556c6241849aab5f185ca6a55ad833a0f0aad0d5a10a7956ae22e860901a656a60ba821cab4f048ca1d55a5883602e2ad1c1230661568642687da904b209445a559f91621e8c3ba559d9166213429f559b81d2089aaccc7d70fa1565e34895958612564e1758700a5e3120420492f0ab23012c137558f850e0caaac6c68d04e1562e30b9360ab13185c11351958902104424c5069a32a41a4033806520cd41a68ca909900c641a28cac05700b2016c8ca55878d0a54aaac2c68d2993010413945078a0e5322ac1c055027e021aac0c1db2a521fac00052ff80e24bfa42bc6ad0501164e2ef88570b2555fea95814127a955f60ac8374aaf701cca7e5579805a05049ea9566aaef18b49d3557582820002a70c58929c14e762cb83b12739132634c850909914f4603993d0aae71ea498188a8aae3011c13955438096550aab7c62d25f955b627286d68e571cac1ba556b80ee0f2c14b556980921312193c13f279d04561938114aacf19eca9555658d32013c265556389024ceaab0c829091d557e34f84eb005a557633d9552aab700a49e75559805e0232aabc67b0d3a1c74a8d952aa95700a402a94aaaaab1424a4144f78b5213dc9aa5553910a022aaa8c699009e520aaa7c5530b47168c2ce85fcaa0b0124a8247c78f8e096aaa6c4f50991552e345850b099155260269306aa8f00bc9e755458a5e4e8aa23c6a7288d550e169868d2a830e6413a553f8d4e2282a9dc37d2a7554f634486d6aa771a0c12d553986d20f623e3c7c702f154de9ed82808dbb1ad434686dcaa6b145436f55338d6a1b72a98c6c105291ece3c887b301ad54be0f793b2a893512426a552d80be50c2a95c03305ee4ed2a94c03906f6096aa93c063076a0a0aa18c0bd027a50c2a92c69704e9548e1b4848707b154862f085baaa3f06b40b04c7d85520c6c63e551d8d1a09caa8dd38511021b42a8cc0670d5a511aa8bc69904e9545623584952a2710fc18755118d3209caa87c0430989543603581ed015d542e020826e8fdf18bc9d347c78f8e1fbaa84c18308e2541e30c8224aa0b151c26255038d420abc14055018c621e32a7fc6ad00ce) (q (ReplayFast.packedGroup 6 0x16c02b8f831e5a140c7c245398282009c2fd85f10bd217dc0ec9583010e3b6c27bc05b0aba3e0a0ecc1db03b23c0c7c28f2d009a140c7bf84e91f010c7e4c18911063e0a6cb4682b3056a0a5435a8e92863f260c73c84f712223da437196810e3619fc12c87ed11161bec29c880719be05041b0831f02825a0421c844b061e29bc1078bf70ae234d4739c6212ca913de4c1843908960c3c01989111ed21c6cb4085e90be217ec2fb86eb004e3ac4735867f05664ed43f493031ce613dc7598059288d13de371871b1d6219fc01382b3276a4e1444087e90f92090400780110872111c27b8ec30d6a0b3475b8e971d72128c76388790e4219c43448ecd074e0df46784ec78d461a947688ebb272e3afa74bceb71d6210e4223804d1d520e941bd8cf489ef1a7436884e509da13ac75c8ebb1d7e013427b935526e63aa475685970762015c0ea942c9ce710e4225830f18e5260e4c18eae931b084c1079028930717a42fd80330086154421c844b061e24447b4871b2d02084c1078983131a09643f6888b100e229c66f90291dc5337e190813d06c126360218213041e3dfc29b8cdf18d60c8404f81371db5260e021871b1306259c7bf49838536010c15a829d130614dc7eb89131f2d260e38d8d2292df05943ce494381423c7c0b68aec922324447b449138d6a0a52488c5e90bf6084c108938f0aa200cc020843908960c3c371871b1226250c75c8e6b0cfa244475982950d361ad476182c12cf92446153891092871c6c17d894312cf14dc691494385f61c6c74389431f2e0a5435a8fd7058231ca4a1c31d054e3182489c71b009601041098211271e009c14d826512260bec4a18e871e1e05044b38f97063a1a9c02c83610fea0a024b3c29b042608449c782c505923ed47eb81db0d3a259c45c949f2ae9259e220844709ca13ac7e78fd326e64d5436093830b4e0f624a1c2fb041a14dc33e88a719be2db4675888d063a20ec25e84c102ea3c1c73982c909da3c62489c29b0e361b8c020821304224e3c75c8e6b0cfa244475982c91d861a74b3e4911863a1a9c02c9495050100ce21c844b061e17ec10884410bd2084c78e8033049209449c79691004a1544488891305f65a0c7648eb3065a1c6c18e898c922712b42f485fb0aa2112c10684411d8e40947ed8ff512860cb47d3831d1306034c48949438d4a00d414d82c705923a5c809814109d2016c045871d293e5292488cf650872112c18785e90bf6084c1088033271e1544124802504a23c742209683065a25bcb4940339e3a10e4225830f0422110410996972d02259c0198331065a092c012891112863b24778c71b12e1250e25585371ea92446b40820d12223b1c7c580cd01a22314b4490130292250c1598e9680675a041088213041e256cb49896f204a3e2c18e832100663e9c778824b026e009409c86632d120a54809829b128525be4ad89670a6e25bc2fd82110be2084cb42824b004a12b42b2496f8422084c10781370ade5a6c012865d12de131cb4c569b895625c4b4cc71b1fbd5a4e4ad821104263b1c764871b063a3acc125897100495a06b4996811d8d5a5e78e843908960c3c2fd8211088217a4109855109560094125832d28865a144ad96932d323b1ab49c2f705f63e2ab42d68506420c6c7d456858bf617c42f485f71dba0c749c554438426083c2b581369e3b10e4225830f0bf6084422085e904265a1478e856106565a4cb4b8249271e5a440128551095a5a6c7598ea71d723aec02f944309ce13a476182d51cd55a6e17d969b12b55a5e220843908960c3cb42856106563c742fd82110bd2084cb4c82fb2d2e256c01284ab0aa25a6e4b385371f2e0c6c77156999d663a9c758831b05f2256ab4bc4410872112c18796850ac20cac78e82fb12b65a5cb4c856b11860d244b75699841a0bec487865d12ce14dc06688c30ade131c4b7871f1fad5a5e17d895b0cca19744b7834911865a562b786d6ad275a1410882132d260bec4ad834312e225bc01256918422084cb48569385363acc14e82a91d625474761569184e6092432d8024ad1f11ec24749678422084c4b3896900495a36b46829d056639fab46cf77054e39f2b43d687056a0aa47bb56879f0e0a747d14f1d8872112c18796850422084c7d38f1d004a09247c5829d2d0e3f6c2ad8ff50d5a3b1c1248f8b05ee2504106890f00661974b468967098e033427288c3279e02ac74b568d9d8e09247c582f70ad61584461813d1de15a1e7d382491f160a7476395870fd24c0cb43855b1fe95a1e35680672d0d3c7621c844b061e5a147d38ec7095612b47ed8ff5006a1ab40338f1d1f160bdc342829d276a1fa49819687a9ba15847784f1d9f4e12b47fa86ad09563f6c01a865b04e609dc14d8f1d20260b5474b814109d24f3a78ec29b1f4e12b47fa80670d5a12ac7ed84e71e3a5a1c42284d4ad0f019c3568213041e1ff4a5e82811de20c54814c149026d3c762558fdb095a3fd427386c505363e9c03380351d2e0b840a083990736022c78e90290f564daca7056858bf608442f482130496009425584ad0cb61544b438ec71fb63fd401a96851f1609cc14d82c705923a5c809814109da5a2e34f93cead0b12ac7ed80350cb61aec10682f712d2244406696892026250c14d82b30db6146474b494389563f6c34282f7006a) (ReplayFast.packedGroup 6 0x19d416084eb0d3e554a1d7c05b094a050417d8027017a0ebc27b8fd7009e01347c38f1904820acc12c87e90fda1fc43c887b70f5e03540b2808689ef050427484f6875f1c7c33a82c109d61a7c44294aa86c3009c2ad814105f63fc438f82c1075e1eac3fb880506c20c54375804d1e22158477294bd2b063e6c0ea81db0d764dfc79c872187963ee2375c5fb0bd215444b38fce875f19d42fd82110be217a42fb821326d64e1412c8f83271e3f3c29b84ed097907660ec82b30cfe54ac3f887af063e00cc013855b075e55fca55805b0ac23b921d7c439075e0acc33f952b0fd24c0c35782fb08960c3c39084e90dd650a47e946eb8d5e1bac4328fe28dd7016c15986af0dd654d416688651f2e1ab4a6e85611dc51bae2f4843904a217ec22383a70ec60df43758ceb10ca15423b1c8651f691c8621c82b30cfe54ac3f8883b05f6009c225830f1ffa3fb42fd85e910ca15447e7853709821cec69243af856619fca9587ed0f6e1abc0a082fb004e1a241d780d7000a55b4abf43af804e0ebc28595448a071abca1443af8a6e1a2433f86af0dae0acc27284ff2afe016c7e741d9863e050417d8033004e10e4225830f0bf608442f4821303b20ebc14d8503271e012c346826505a6154437d87210a6e3ed47cb8f0f03b6016404387a9260602443b18fe68e4308345b68ceb0e42221e0ba8d1c8e4333ac22084471e161d141f3872707ae33e237dc5e90bf6154410686fb19d62db46928d1d0e8205d479046fb8a6e3ed47f18f0f06fe1bae67886f119e5140e17d80270872112c1878f7700b21bac7c785030d5e17ec2f486fb2852154237dcd250e763472375c29b02821a2428186af28521b5c7bf84e50cfa12f49e9808a8a071abc37543af83b2050417d807f063e10e4225830f075e5a3452586af0bf617a463a8c730de231ac2a8857528d10ebe37d831e83b30c7c019843908960c3c1d781d90a061bee34693c48a071abc14a8315057a0f840a082fb0872111c28187ad290a201c1d3835f07f2318a0ecc3af063e1abc0a082fb0066009c16485611db602f40ec87ab0f6a035c375c53728523dfa0ecc055057a009c04581d92b050ebe1d782c9059a3dea1d7c31f0d5e0ebc34686d889ef14dc9b743afaa6a3e1218fc033001e004421c844b061e17ec2f884410bd2111c2fb86eb063e0cb427b829b075e0acc16082bd110e1bec7c690170e423f0a443c4470bee3ac47618eb70e431a3435a9465111d1bee2f485fb006617c42fb86eb0896110418f832d09ee0a6c1d782b305820af437d85510662009c007801108720c3c0a08721110e14dc488488785f6049c53547218e423f5c33e88a70a6e13a4404c88d107612f2390c6a5094a0bec37186b510123dec7da868d0cfa229c29b8671110e2594390887890131ad422385f7273e5194404868d111f19c4b3b8732901317c426685f70b823dfc7968f930a6e166468f46fb801e004422385f7009e3e1c4478f7a875f13dc14d844b08820c7c19685e90be217ec2fb86eb0066003c0088447075e1bec2598809056a0ac47498e83111f1ad434594650ce21ccc28594348df70ebc735831f1ed21c6c37183151d0e229c443889128e2225a1d7c44b08820c7c19881270066010c27b8f690df6202415a82b11fae3ed41d78fd28df7112c220831f00660104b4085e90bf6010c2a8803f0e361b8c27b832d062a009c21c830f0be217dc37d8eb1114e221c44887110d4a1f9c7c146fb8e360a6c21c8447056a0ac437d85371d863aa428c86b5286a222e76683ad0b120e0467646fb8cfa1b8c1068b6d0df6221c446888f112220ec3d087110982097434d86a302ea0a5c78583cd1e4913de18f8033004e13dc445880905f219fc9da87e91122260c74d80431fbd260e18a844b08821b8c38d87110d4a225c02187e71f9d225e22584410fce3a2a445c43908960c3c18a8441066217ec2f484b30aa2222c44b86e30e36250c73588a7110e1f9c44894711d15250e0208f48912f3a6c0208f8c911719f4013820d05f24ed43f487ed0fe22244445883b112e3b2474d8537007e2db463589430981225e371871b0e22229c352967891134e1440248099012013c0218e7c90133a1c0208f7e89ef112c220831f065a0cc418a8033004e2024b4084f70cfe4ed43f487ed1122201c44483610e3e1c6c80b8ec90d6a15747fc805b2afe13a480588651fbd22262258441062a050476487e70dc61c6c38886a51d7520262258441063e0cb41988315006610e418785fb042217a4109938f0aa220240a08ec91e061f9c371871b1d761a9402d871109aa211444b48098096084c108938f062a009c10789831d2e1c6c7638f0305f60d84402880911121ebc45380871e1e074c0ea81db1e6a3ed4783c3cb28553c0e75c84e92cf13b1e38d821304224e3c04587ab0f521eb49b593b9100e0d8417d8eb91d5219f4a708ebf1d9a59fc76182c90d6a1454a1a4e979d923f7c17d853718d6099414382c519d633e41f38fc29307084c108938f00b659e44c1855d1ff1260e38d82fb06c2201444488a7122315747e744f7804e17ec2f885e90bee5a047588f8d02821c6c1b08805101222243d788a71efe0134781853909ee021a29cc211041e074c0ed81d51ef63cb41e581c6863f244418f8f488a07050401385fb0be217a42fb85390116)))) (q (q (ReplayFast.packedGroup 6 0x84c10781370ac60cb274dc3090e093a5e20c82d89d171a1c9d84e878d6a1b62741c08b27b6511a737c05928e6511a735c14d149935ce108820d00960e640fb818892cb0af47df416982d23d844b280330896084421c844104261a1c74b830904923a1c7358e9b1ae63dec74586d904c20b240128e7f065a0c74ab6898313023a0c7374d738ec609846b94e879d0e25942fd85f11e161acc2b24f0b9d0e112c4b284391d2e0c2401986871ef63c2a7c2ceb31f523e6c4c18edc9ef709241088213095a13fc01282610db53a1e21c844b1d2e0c2401986871d0e139436f82611e871d8c36b4f1d805200bc75c4e878aba084c108843908963a5c184938f00661a1c4b28f551eb23abc017805b02823c7442387b101160a9c15e8f4d1ea21ad47434f1d9ed215747ac86a528d53a5e4b280331d2e159c343844b08823c74aff832c9e4b3d542748f589e3f10e422084949e3b25940198e970ace1a1ca218f0b0d661b5a785c5fb0be2159276ac2d32a6929fe53f8ec714ce0cf45534ec786720d1c5374a7f94c229fc1a98a7499bb33746b483531aad3a5e38380329d0f0b3436c4e838426083c2b781369cfb197c36b4d73aa6a3a3a4c3d305050125960198965011e261a529cfed09d23f4a4c5c02d00523ac2047c687011e1abc2b386d6930f05a47b0496582d225947b049118896110448849658d5e00cc372843908960c2434984410db20b24488c5610e430cac38b41698066112c1088439042605a43908889271e0c2448848898ab6222427684eb12c9222674584e71d0d1c860b484e500661c844c384ed09d622244438eb89113262c44488871fbd22262ae82c1110e1c747bf8ee305ee559c4448cde9317221c7e749878e4205a427280331cd63a6c73e871d05ee0ad4ab387ed100e337c737855d1d16139c74388878d22221a390c169089608442208213271e1c847358e9b1d0e1c742738e8b0aba39bc198813d0642261c14d82a92a6239fa4c3c213042209242568025041a321453f8b7d04c23394069856b1ae5223e0698a608e43084c108938f04920b0427684eb1d723f7c7e7871d095a00942ae804b1e1e05040148fdf0896083422083311dc602f402a8321131632145be898704ca351c0b3816b0f2a0c7e3d5808682d339e41608a53063e00a40a08169111e5a2c390488f82d239e4529831f042608449c78249095a009402581410582112c220855d0fce223c3d487af26061f244418baf09fa3a0c779805511523ea436093552706165c6764e838e3a528c6b483211dc533b67798f1f1e8622a40a881d51f52069c1d8937e975f402ca518fd29177015402b8ee927063b52447c0292aea52ac04581d31dd2015c4428ed48e430504014821304224e3c160820f1ff23f3ca5188830f5e55d404581d300b2015c4478f9b1e723c440e381db0e4105a673c8a53063e0504014821304224e3c019869304920b0410686e5175e259425186790ac2156c77280bd00aa52ac3d587a926d61ed498187b9097e12f445481110a5e3e6c18a87050d760a54178826104be035401281911e2205a40ba88bb0f292ebe73c8a53063e0504741431f842608449c78ebf1d722ebc18f8ec8975f084c108938f1d7200bc33c82c10e3a1a74a518e9710fe3aec9dc946a863f00bc18f4a539cf2294c38e8baf1d623b24016831f8ab63aec676831e9c3f3ae4488c691122133b62b08cec975f294c38e8e79058200a40a08f1d0ab63da2529ce79058200cc792802902823dec7858a531d8e3e12529c43908960c24106855b09fa294c5d78d1701a615ac70f4f7b8d3e016c67c808b1f0a1ebc44186d1294a19cc7bf8509110d3c961608ebf1d6219ec0168e971d761a7c02d94489d2f0b042ad8ec914a61a7409c86d1293e3a5a790c8851e693c76b458f0b85821b142fd85f10bd217dc7c195792aae016402a80571ff23e6c7728f3927a253f41e582e29e073f3c67c8f7e9d8f0b04abc955700aa402c2b18ee89d2f59ec04581d300ae22147564e8380520c7a67cc05b2abd294e2ae84fd089610e42208447066233b45298a772d0a1b049bf93552706169c1ec82c5081e0c2454f833914d133b609f81411d4d2bb6033923c930702f409e948092cf0ad4ab349658ab63f3a488c545011d225e02d84d6911f0844106804b0315223637293de91170844106818a910f151426148858422083c2d481c890cb0844109866d282520ee3488509100b151426347638422084ca3c46fb8d0e145436b46eba8ba1ff442284d8875f08442208447041e07240e881f107ad0d863f58086863f0b04b45403380663d920ecc05703aa021a019c0331eb9035e05e813d01ad00ce21c844b061e00cc18f81d91cf20d840218f550bd217ec0218551007e010417d8537075e14dc2f485fb0aa210e422385170ab6344478884e71e321abca9e83ad0df619f616b9534875f145c2ad8d11075e13de7ac84e71ec10ebe020803f09ee1abc1d7943489ef08345b68439088e0eb44438cea875f08345b6803f008210e422380a105ae2bb41d2816b19d50d860138e6b0086010401f8eb92d023ac41b08ec3075e1abc28c953c875f3aa47588eb90872111c44543618cfa1c7c15a8869270a22042ad8ebb09ce1a7c36841d99d5e0c7c01980270872112c187814103b20d841d784f70ac23bb227bc05b0e3e) (ReplayFast.packedGroup 6 0x22c3d587a9270a4ee414684a5033e0c54195828f066201dc144810f1f0e3b0c7768f3f048255fc17b80bd0f2a192c5eb81a109ad043e25281690066014c044898b01161ea43dc93b927c21a7c26b889b1db63ac479680bd021e06840d289490f21226e0b4803300a6022434f8f652af2551c70f428d9fe23e2c4348f80833f067c0b4808913163d9404b88fb2d1600cc03f82dd051a01dc0b480530112262c7b2809711f6022c3d493b90f564e1400b8f871d863bb479f95872afe260c43d8fd70d06405c80e889b203535ce27584e9200a20ec7eb47bb9db651bc7c6419f80fe05a40448e6b27c205a403f814d14960cf452d409780fe00cc03d809705ba110403a844b0656014c00480891eca156c454819f1f463ddc75987bb1f2d22a627a95f6833f00cc029819f202e3e347648fdf0f7713b4abc419f93164f84019805302d2511c3fe87af01161eec1918c611d7213b47bd4097806601d403d807900a605a403f8f65012e0b842ad89650112067c4548ef31dda3b74a6f8ee291531eb43d487af2606220c55688a92a7e405a556cfa31f52528c7cb496589ea19420cfc0891eca13943288f1d0f76067c27688cd1f2e3cd46b988a91e1e1ff43d781d8833f1eec78e8ec31e7e3e8c55680bd033d1eee77684ed1dc5067e0cf90050f5235cc0ec8f188f5b52ac7574733a6ee1e02328c545270d025e019807500f6022404b855b2d09025e220803300ea112c03d832b02d201fc73540899eca0a6c04b8fed0ec63f9c7a8803300f60a6c04b8fed1fce3d44019876300e63fb42fd85f10aca1b9404b829b088e17dc3b186bb12ca55ac16082b31fe23bb479f8f87094a016c09f86931ea200cc7618019001200a405e93df04ea09cc1cc839b05e23c6439981d502a252c418a81110f761ef43da879510861eb406b865119ba02242978fd709ca4e1a4b2c2c112c9025e14d95351fea1ad404b8e79054e3e7a7fac29b29d13d460238f50911701344454fed812e39e27f3cf4905763d827d3c69109853e3e0dc81fe9ea31a4c1838272812f3d447a6806d012e0a6c0198fa71f1d3d4604b82a51ea1025e04b81f91eb93f6e2a693f29f8705140194fa7860e3e9a04bc0971f7f002401e8032812f3efc0a58033012e01b414d86df0fe93efe14d80b7015e145c28c806d1f3e0aa480247c78d060e043e34a8994c6034c5444e9b8092151c9f94cdf889610e4106821301f203f4023830a99bb13a426a4c79829600f40594c698422084c125807b004926be342803b27aa4ed24cac2a10115193e0268190833f090c3dc9303050209f4087864f033e1e424c6c675055e1b424c0c61308ce1e024a1d2fb091d23ee01980091ec213b42758fcf10763fb2466c4ed1fa5219603d95308feb3d841548f4c8ec70a9c1608fa28dfb0c74a4d944682f30f5415283b518f1001e003817889ef1a1c36d416980663abc09e81411db201a473c403382d23fd40198169100a250c225843908821fd427b830904c6098412f86fd04920b54168876310ca19c42568981092a402c1088213119a26544d78f51014e0fdc47d4981806605a440289430872112c27b830904c21d8c131824910ca1fd437e8671095a0b4416a8441092a402c4e3835d135d13de0198169100a250c1088441042613dc124869300820b1c16a8277004a12b44c092f3201626bc1a88962930312b440282110426260480588cc9303112c22081491db20cac979900b1e9a0c6c66e44f7806605a44028f5502d200cc402894305361fd475789810a5e112c22080351e920bdcac387ed0f6e035c27b49818a5e3d247aa803b0d0a3efcac344f79db226342b0855d065a0b3c27b494d892a29fa3fac0330872112c0b487f500820c2438349459fa640142738fec8feb084410987f50cb6197401247f5806605a440289430896084421c8213128a009433487f505aa3a6a3fac21304222514012866900661c1475782130422251401284ad006605a44028943053617ec22584390be211041788309058e0b444a687f51f9e3e5c34f80671f8620147cb856128623b8a4a6c4ad1f463fc43568067129a1584a188eec929b12b42fd844b0be211047e147f5895a112c220894d065a2634b42898109ce3e6c7728ff9297a1c743fa8cde929b12b422584410ac20cac4a684e71f363b94350952c929b10e422089c713020d1c24a89ae928b00cc2258439049219ac74d48058d22010c286880492873f6c0b4844b087211044a1824904960c24b438941129a0bdc4a2898d0ac20cb24a2c24b1d661104b388ea7063625124a6c20d121a092475880d3019625342b588c09287409421c844b02d2404c02083091fce3f6c4a18eaf1eaa0bdc4b387ed100e3d7428b8c6909ee156c2ae8f691db21c7466f502582d2404c0208fe7056a3d22809cfe70426084401290130cb605a47fa82a9056a0afc05a87631e923d347a88275081a0a5a809c4ad1fb605a47fa894b201713dc7aa4ff58a2e3d727f3cf611fb705a401985fb089617c422086870a321b6c35786b50d663f0e196898d0ac93efe9af84bc9f4f0104b484f7b9d860bdc7c34eb99ef63ae27c9c16f2c5d3e3e7a482b11ea13e2e2fd85f10bd217dc75d82f71f052ab6776831b1f4529a67bb831b1db528ce5568a3301a629a252aca2b14aa034c5254f7b85ee3dfa785c44b0882)) (q (ReplayFast.packedGroup 6 0x523a285c05b011205a404587a927724c0c7b280010d0e142c29c86b5279e192c3528ec92afe1eec16486d88c9b3d940008e8b00b602240b4808b0f524c0c343850b2bfe14e62668f852d0a215a285c05b02d2022c3d49303006601cc7b494471e990c9e28595f685033d747b2800105021ad437d42818502043c7b2800101121944004803300923e5c7cd84e9004e3ea429c86a5064e3b72140c10f001200cc024800101123d9413c80590c9a294c32885392d0a1a443d49303288e0a043568ff88d23009c045813f1dd1194637286af1221193613c810f1eca153c00045f18d5a4fe22a7c0090bf617c437d86af0aca14e62258441065a00cc109820f028e04da087c0010d66043c7b241d98d0a54a20cfc19f144605b4518419f82ea05bc50d410f8d0e025e27f86d6800301fc0448f65089608342208097000213941cb8f6109d613b4466854d1f9e043c0048027008a011c4448f0f1efe3f7c2ae83310cf61c747718055027e0c845be819f010e39bc3d587a91f2e4e143e486c126aa4dcc12d93830b2e0ec40b381a71e69067e0e981d51e41043e25680891eca08341098c691fb603fc7cb814705e20c1c3508ee31efe2284016930510d102361248047004900060008f6080071a4402481da8003025c03f8f65000612b40008027005e00b40158c690a9e043a000c0030ab6025c0018001095a02240468c69009201140238fdf0e3a076409f855d1dc5023604b80030002067c0448f650a9e3e5c04680591dc604fc29c808a8a9f1a44aa64539ad0a14e20cfcf650a9a0224004805300f601d49f981391152022c7cb95731dc50006001809701123d941068213096600040cf800900a601d42a6855b1fb603fc09c82f1060e022c4d78a690a71067e001855b000219e42598003012e02240469685033e015429c813f011514e63d487af2606220ca818aac833f3b7429c8059247902360a38f0a8003000c256809718d20114000813f011a1574769408d8ab612b463480470d8201ec33c8089027e14e42a7869d0e3a220444194bf270a1ebc0cf808d0aba22ea000c089000612b46348097008a011c33c80010c9a1ea498187c90ab612b46348047008a01fc22584410ca20cc4432937305c60f2c36088bb00f612cca518baf19da13f42cb93548ca3040c2a7464d895a31a402280470cf20004360808b00aa22ec2b1854fa94614e62fd85f10bd217dc2ae938a80030024440888326d64e143d784bf0116000402b81d3033e3bf44428f14833f067c29c41d9841e3dfc787867b1fbe1a74368888111064e143d793af000207647da81d31e0e3cd20cfc16f04b5043e7bf8f0f0d263d44183827707320b82001c0971eca000c0878027005e00b40cf83298a9e3d520cfc20d042603fc18394e51efd043e7b2819f021e04e47ed410f833e043c0448f65041a084c2a68fdb028e03fc77282f1060e01547c0808b0fd621a20edc54f0995067e7b286e503b615340cf41db808e002404482f101ca076c9c288691e91076e0ed884129523d620edc213041e016c02c80551f363b941948136833f011c02280490112083410780fd0272067c3d5808b0002016c02c805703a63f3c7888f811f363ce433c95811e0e3ee20cfc0891eca4e140cf8f0f1efe19ec12d870507021a3c7f1419fa6d63d940878f1129c23ff434787048007025c001813901123d94106819f00b61a7c0ed854d1fb603f4013804705e23e3443493bb09a9076e34f80891eca083438e81db0a9a4fcc07e80270092011c1788f7f0cf6546a0edc69f00b602243c994a2833f02247b2820d1ff215347ed8e9b01fa009c0238fcf05e23e04a51938910d1000e04b808904220834107819f0496000c0878ff90d3a1c7432694a311061ebc045800100a6015c0e98f39038e0f2c7dc81db28a63c42326c0891eca08441098fcf09560124012864d00a65572087c0892d15000e12580891eca08441068213004e000c017802d0f5a1c7432694810ca201cc01284ab1e060c1c087464d8bf608342f885e90bee084c7c1864d1f9d1eb610682131fbe19347c64651841a084c7718edb0c9b153c18380fe833f067c7b486a100b2022418e871d0c9a511a0cfc09701123d9410682131f363ea438e8cf91eee0c1c023810f8a9a03fa04bc0891eca00cc0b4800900a6025c08780730ca223ec0cf8eb30052022c3d78883155a20ec7cf419f811200cc08780730ca23d9404b88fb0f5a01c402981690d4220fc78e802900563aec756819f1d923aa457692710cee3adca338ecc907f00cc02981690112022c3d493032a060c7404486a102d24f3c7fc47ad8066014c0b48ec31f46405c0148e828ca31584087419f9d863ab47598ed109d621f2087c0970066014c0b480891eca043c0cf8ff11dca3aec05e865129561ea498187b9297a3e6c088831506423fe47b2869300660064372944b27bd194627284ed0ca23f3a0cfc03300a605a4044819f09d61a7caad869f09d60224753883f0f590a3629782898cf212f20cfc03300a600240b480891eca3b0c77680291ae6022c3d49303033e3cfc03b8fa303431ab4450419f9eca3bb47618033001235cc4c1901702d2025c03f819500fa1aec0cf83152835067e7b280091ae6014c044802901161ea43dc94b8821f025c019805302d202247b2844b0882083c9f0898b11f6) (q (ReplayFast.packedGroup 6 0x1e1405c545ba8b63b6aa38d0a105524322a37c36907a951ae2e984b5252951a645b8782a8631054a1854678c5e51969d3807125f9516e23794538f0a126aa24c46f030e03bc110423b841e08ec11b40af807a02ba742ce85057e3a52a22c5e10bca1592a18d4311b0d510e2928564a8630d04668542d888a0c22a15c5cd28531e248fb5417a82e3572a0ec03d0161505e1a08ca6a23b04240d2911ca4e349c485054138d7e01cc14a53f980d2002c05753e18d621d729edc467262e1f7cb0553d580d202cc005c00b026d4f4628c86dea79f50ac03580aea777161c2fe53b18cb21b621c8c39108a14ebe0d893af107d3ff631793a71ffa4bf29d7c3d90d7e0a540398236a72f00f418447ad84d61eb2192c06d06494e3e198832b0d764e2e0368296a713004c07c538385c60b6c03694029cfb1a1c73e8700a633122c98c536f810607927c6c45b091e20a445683451f194d7ea5895ef26e60a44b19935580ee52ca93bc009052149d6b209373052201dc2de5271a1260a8c864523d88ee0fac247502986d6055c1d25025888a0eb280ec45b0efd406e3c48f74a02f1e348e9501384be0c32805c40d1f1d3ff60d48fb89ff309941d24ff588b21a424c3c063130d3fc6034807103f93fb60f893a69fcf1f8c1164fe3849e3cd27efc1b307253f6e1ae8e649faf4d1c3954fcf8bfe4c4a189c1af06253f0e03480b29e4303d47904fb98262505a7dac6130f013ea623f82329f4704cca534f9f84220dac98c4f9b8c26119c7c982189e9b171c101412f825e3d327cbc25107493b96084847f1dc93e4e9a3930a9f1b1e4c6bb4f8ba8120024a024f878e860e9a7c2c74307513e0e0bf818700493e063a183aa9eff11ec202894311353dee34b8742980b11e423d8c049ed31b941854f59888a10dc1d34f4d825200927a1c17d00493cfe39d92069e731bcc6904bb78c1e184c5db4f3586d60092796c4650c263b449a387809e4318641144f1d8e6a0eb2293c17f00490bbe293852905dd3c661128227008a03ea78ac227044a0114a024f1186da1142787c1a504591d8632c86550ec13b2676483ac9de711bc7794f0b86ae0d146414f078de2480a781c06d0521030e06182ee9dfb09a41864ef386163bb61c584509dd311dc9944ee58c4608ca771c19904593b7624484509db739941ae8e129db3069431182309da71bc4b104ed18c26594a766c8530c264d1cb294ec9888a0c42763c36929f53b0e23882249d83097c1714ebf85ce0c2a75dc94d2c052636350898c9d7318042c74eb780b249c2385c00b0e15288e34a8a229d67187c98f450b8d06142a758c3451d8d337602d8cdc9d5f11847c94ead88e25772754c45f2b853a9e23795da8417017ca6e4155841605521b3c24706cd2ea62318ba88e57119c395454f80de153a42bc06710ad3a6e34b96769d1700e4a704e8388e6566a737c2a9297921ee032887a9cd71214a1d49afa4ee1d9c3b5927490ab083442a43938c5e26ba0acc39302b131a62568c689c3f013ca884d7385aa561267cc51329b133b603d935498fb013ca0e4baf890a59825d4c6112ce92bb6308848f264e59d2556c60708be18dc9b3966e872f4e1c1cb830894ef119c30987d7115a0864aeb930a94d3182c0b684670431294e14394149447130c30c965694371834b2946918c221a424d7c48b026a08fa4c5c6bd0b5a138a4c1c4732be525360749628929311bc10680e92636179c114491183324ba247dc61f0c0e18da466cec11d7e17f245dc1c529a1127624e8230915310fc219830a800f02f401880069137188c0cd8230911318bc442c12525f921a6243958e907f06c424483d48f77111421a825f06151eb623795bf074d1e4e22d95b88e57184c10d4721973603346f7470f8c32089a348c0cd043519463018638878f1a3c44643c5878e10b41e2464d8dc61c3a14cc299274d05660ac872a8be30164a81454f8a0231e22a6c06b02ae079c0e6408d8422084c04645458b4e1d7a29cc68f2889146e3238784875f01e444e83ae8a170e0412d43af8b520eba194c5450e010a065d480cb1a21076e20d82d881ff01a47e140019eba076c000806f1f7e00cc1408f6481db03b4380409783323ca2044c0b1016607e416d4001800239e47df8329012e02247b2844b0882201414080ff006601b4034832b0a1601a476c450b80da402c7a68c7d0636025453b432981123d82193c0670be1025e28b81da81130004044851b1cf102267b286872bfe3d94745808908961104196809703b601a4b4283270652142c04a86de8a1705a4225843914c2293416a8308865305a421c844105e21b7c04a82d712990c9e7b280970012076c140c14b1fb5076e0008e78821f00ec34293b4812f3d942a78f650d0e3d0a000cf650502025c0878001064e3c9207fc1391fb605a204bcf6500021a1c07f86b3012d03fe7ac80010a1600a401580ff1e3a3aa4a2d8ebe81ff3d9400082810a1600b4017868701fe076c7bf40ff9eca0a04285802f041a084c183832901fd142e02d8281000202247b2820d0426142c29c83270a9a3f6c0a380ff02720bc4183808b0f524ee43dd89af1dc651bc7ef45398a163d9400086870dca1534380450b9eca0004019864d0a161b94357853900e6244229cc6af0dca112c22087210a7253aa325c5670e0114e616493e10ace) (ReplayFast.packedGroup 6 0x9241278f869d2f097c74b470f81d61c3a7c3c66f0cba3e1ab90cbf317f25c64b8fc79308b64ca2b8ecbdd17de0d34520571b88fe39ca60ecbdd07e23072b8cc3ed17d95c5e19b833b14a15c5630286030c0238dab89c62108f659527c2c5f30ac9293e20083eb149d1c9e1d487271f095c46427863aae0f5c1c530834b14995c3e1a8834506ae3182b86c45708b629c2278c08309e13e16aab8f84ae170fcc549570999b611946b056178df21194b0b4cab99561194633570786720cfc525570586820cdc5335703994a56e46555701824a598ab7fc01500120642b7ec4891111203623d8c58870b20341c256f7adee399466896fd2bb20d0c6c356fd99a20d3c69c56fb882202e2b62c4810935503e9e286af281d3ed623387d7115a1cac7da80c72d895b2639f96c8adf3066caae889aadef36fc05c83e1081e106c59b8de906ca399caf18e4e910b18bc2428884adeb38fc560560d850e5832b79d4232b220882b78c3f303c55bbe34b8744ad871d1c9038e4dad8639346de56c38e7a5b0ab76c40f082a0dd2005c069001602c2b75c0ef07a30604110415d87a20572b74c01b002a04dab72c2db05b202b436b415d82ba5b92b73c41904ca028416c56e58e5e0dd21e1c47d078556a622f860d2b5156661488f0300ee07ea078c619030203c23eac1ab0fa93c862398f20877f06641df41dd83ba08b6acc822cadc712143f756ad82d65ab27edc253236538fe7ed8e3eadc311541c240f181e2088a1c9c1c507255b7e22d8780adbb5614a0e54b99f7252e401256db8b06058422485fca7931af49e456d98e7a5b5e3a39206adab15fc25a858aada705bc99056d188fa37a2b57c60f1061576e23694ec8f0711843c1551b8d2e546a3cfc79f07093e4e31595da9e730f941c24e3f9c2638fcaec8e650692361a71fd6af08da56c47c98d389c7b38f471f8d370dea398a71ece3d0de23ce271ece3d1a695b3e1438413107d4d0622f9340862f0c5c40e56cd82ea459ab65c6930e015b2622f96212ced5b1e00e8017026d1dc63a98770ad8b1bb4186535ba6b63aa2726c73f1c995b0e39d8db2ac6b119cb1a56c181e60c22398c7310b060dd2b45c3e32cad37366e6968b1b3937361fc83e71b995afe1438487269d5af628080b0ad77050484056b98c265a9ab5bd135027e4202b5ac01b001a03e2b59c01b01f1578e3a0860b02de578ab58c7852bb104d6173813510d1581e2409606ad5f2f3c73388a51b7e5aa472756ad82de2efab55c4611da55aa6b3b93472b8d5a9e1fb93271d515a96124824b05b558860ba9620ad4700f407c56a18caa1c5a99ec48526795a7e1b783d8ad3b1214b4dc46b0935582e309960aa9831294a60569988ee37a2b4bc19b03bd5a4e240840f092d3e4e1aa8f931b055a463598670ad170fb46c856898c5e10cc97e54c180ce530442b5687ad0e21a21dfc47d102e4be41df822d04f2040c1955687888a294a385c70b0fb14d069a08829262f0fe4247481388ce4c5a3eac36f14a51e7e3ea881282e3059c0b8879ead0b0c24b3dc6932cf55a0e147832aacff0b9c999830b008e59f63468274acf7010413a56798d1a0c32b05d60b26554c5e3eb88ad262e0dfc985567788be18340ba8218abeb184c0ba95f4aceb20a4b2bc477091d4d1623386130fae22b49a25635a90a4d1c7694ed988fa3b629a2c72b268a1e02a8bc7d70431206602795168787069431183c3103208c2b17c483092d58ae3448744ac434d6c1c2560b916a1e94754509d8c26119c84e872aaa4b011ca92560380960402afbc047008a0e92af9cde92bbb1d4c72d55db8aca136c2bd55d78012062aadfc3a900960e9aac2c013001203eaa2dc47128b5556eac280410749516e0c1955b2c5150c62e991f6914b2294a2d95be914b50c4a2d84151149570e34487430cc21b62a18d45b286256fe69c83511c2550c6a1895ad88d24faaacdc707240538f637c8e3cab331f4c3f248a599a20d3469c481b90362292ac7c2ed2c5556161d2955704e5560634987028e271c4c38a86709fcf1e6c7f341c1838206ec012557fa94e01dc1954f118ef23c42abcc045008e0eaaa53d4a7066155ce83c906f054641b2ab8c72726961d0aab3c7532b59557e2c185fc9ff311c40c38ff8a88718aca21555d8fca1c2e3e981de8a4f11c410686192a12215438585271d85276e39a8163264127664ec89db0049556eaab95710749555e1d286970751554e3a785c0aa8f207c42c853d0bba162a76ec3691db955162e3857aaa7f1194adc55319d5a10f4b1a552d8c161df2a94c58b0bba14eaa8dc2db05c601b49bf42ef85de1142a88c69326a5540e03881c6a9fb101c04081e4a9f74c5498554e5890a4bf29edc16d27b5538620381e2a9bf1af43ae54dd8c5e4c22a34c7530afe06942cd4f9386920cec69a4ed19f263b4284ec7df28d1425684a908305724272a6cc19503bd4c9e993848ea97f1d4c2bf849d8c461272a5ed59903c952ae30694aaa713502400493f4815f02bc01e9388a97306bca6154b38c1a1164a55c16d0431529e38a82970655505e0da96109e173c2ca0b54a588de09a49cb549f8022008c0c5549b80260a429d8c6b127621d72a2dcfdb28b650c42418e12a92b17b4a47c0df018952162338690a8633f6ca188e12a9033ee4a61547988ce4c5aa18d43128e7))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c1688505115e40d4033876b20014c467ad80671e9d22be7dd80671f29141616382d12f7a5f1c221844907ae141445785052f924c447e457c98a0a0edc80857c7af7a0b1c16897c526063d3c7378efb076e3b82bdec2c705a25f1498197c72f7a39bc77d876b1dc15f1e163829b2f8a4c0cbe3827f1e9d5f1e16397c71f620c742b19030af8f112422182c705a20f5c28293118ed63ef2282c5050b5207bc98857c590fe0b4416382d5053619dc7b157c18ef61de412484ab0d3219c27e3c31b0ac63bba33bc77b0bf2113c2f785e7049219dc25688b90d324f247e348b98ef6113422188b91f6e528c7e286b90fce1c5a45cc4ad0ef617e43bc844f0bde179c12488b9279219c435c97c10ed63fa2be0d4a30ed640c2a46d02729463f7245cc6930d2e22e4350876d1f5d22e645c876d205519de22684430cee52342b0832aa91b5f047dd8f950ac2523477057c38d3e1a847ce57c18ef65efc35b8716af7f1dac808851b20755ef67ca90358ed63ec27e3d0351f7a3f24a1f87671f8d40d63b69035206f1dac8085035a87e1dac81b46778cee3eec7fd94a30eda3f447ff943f1fdd19de33b900d0a3640d233bc69f0e3a528c36886772f7a53fc7cc57bda9fe3ebca1f8fa0af773fcc7ec84e91d295ee633c86771fc95ede356829d04164c1408753b585f24ed287dc2f921f55ed60368041058e02ca559c6430b451cce378873295632acc56186f915612ace37a86f315655ece2368220af631abc35d82dcaf5f01942cc84d8a34355cc15d82af23415eb69d49656af5705b438594aaacab0424b2a57a988ca1bcc39956558c421814b2a57a787da595abd2d36711f55e8e3148485274d5e860cc93ad07ca557212ec0370d060972bcfc51718f154961cd9524a90f01ac01f9486888f5e7c9564441888e11041ea579fa18613a494a579d80d202c2a50c029054e52824cac02d13294f9e02c82a70115229e35693e6901314dc01a8809114d5e6e01d825caf335bfcb1b429580da0a52aebc0152bad5e5e0cc979588fa428abc9c46f04be3b22bc8c6130c664d94985578f8d960fc43ba578d882e51cabc5d01d0ed2123a2efc89f203914c639d860f0eee15fc30f849f10d621b442c88ad0b161dfc3be842b0a62177abc4c46b29f15e1e2479613a75218ea98bc455262d5346ae387412c25504e22f8218922701cc4894297a8265342138c26f04e2002432a8296a8d3188ca345531882e54c2787c47d1e1d1f5620987d4976f18145db450b806e142ab37c45f2cdd563e096958eaf0b112c00086ed08720c3aaf2c4732bc91cce3028732ac6301e4b18551f88b2547abc1d3db18991eb634487acaedf16a4bb7515188f211dc6aa513fa4b244fc18e9150af0311943bf577f88c6086a1ecc43307b15df60c2826907495cce1349732aa3f4c9c10d492582fa547a490c9210e762492bbdc6210c3e314ab8dc1092e355de63108a48aeef4d1cb0a489b88f6226abbac07728194bde53b872b088a4bda9dfc47b277d5dceb0a8a669f5304247d457718c62174a7c2c62b0b7117ae2f58f84aedf01e4271572f8026002407b50db8d8219c2822c6212cb140f681e90450282436ab8bd585044d287e5288405143d0f4e1e985b6a17743bc09e912aa1535cbc2624d6f9ade42a4b8b90baaedb1954271576b88c60862bb4c33b1a1d5d9e1a2976586a233a2bb1cc7506a22972a68c3d329a25902bb0c43d08660e9aa3ad4750ac9006e00d800d01f55d7e0ad818aae3b0924b8e5579aaf24fd2baec605158d3b761078edc95db118c5764e859d0a0af41608fc0aeb73e0c1125759896219b4331875d0b814a3622c821a9adf35bc94684e925455c76126830aae2f139c8574d6f89d613b49444a3f8c0618046b74a3dae3a28f41ab8a3e947b5c5c51e57578d261c22baac6ed0001547e2c1951eaea75d4c5b5834516c95d4e1a8833b16f15d465d4974f8fae5d36436863aae9706e4a375749a70e130c9d2869507555cfeb9f84c4ae8f10543c457458c0a1804703519b8ea6466aba1c16d03bd5cbe027972eae835c4c555573f88e2061c0248220ae7b181c3008a34ae6f11c47f183a9074e09247c15211a4225a3aa00c19521450a6635f9401053125661249736918725644638339118525661a8834512b12fd65fa8c510df23102073c0e70049532634994c8aa3f0daca8f422f8c421e9c117573b8c0a181c3018bba947f28fc1a5971cae7318143018ab2ae0718143038601178532ae6559702ae6f092c16c57358fae2ea27a1c03f1e8602d260ecc1d08060fb45ed5733830a014281ec13f027a40f290bccdf0065484622c845708b62dca905c06f008202ca851c6210f4e08c2776c0411f850e561ca8eeca12b187c31b508b83fa0e641015085a116428c84282a305764252851d08b05860ab484a5085a10a0abc905508ba116428c14f82b72129428e91f82a12145422e90b92110556422ab98c18502fa3ee2b97c46f00920134764572d89c619842c350258d1a1a249fd830d06160114812572b8e764ef2b94c36b02fa0582b93c07100e651bab8bc35117ad5c1e302901c99b75c1c66d570f8c0a180c6fe4f35a66a3cd422851c186420c6c8e057058c4218e266dccdb2e0a5c5c6334cdb99b631ec1a68a74a4b30c8418d9258ae0f5c3cb8357258cc25c8e32a87429f0f) (ReplayFast.packedGroup 6 0x13242738e8d0b7f1af42d3875a89930a6c3bc94a31d3a1e1c207934286531b0c19342678da6099c19484eb00b216fa194c267260621fc369829b065213247ea84ed294640342ad8fee899313244b28fee8993554427284f5131a3fda194c6d3064e092436183290956013c34c97c110761324384855b0d6e3ffc3b390008e131c7c2268443065a3b2c18e8d8a89931dec2fc844f0bde179c8158ff727921d9c9004329864e1b0c133930310fe1ff43d787f726d60164369877b0652139427e8fd12942263401782891d7a3fdc2978693060e1c22194c29b06523b840e985d30c8e3dd2194cfd11fca1d9c7f58fe90c8e1514141c40f0f11099e02c86d3064e0a6c14184ed09d60ca4361889704ce26947e89447099126962558059049239bca238ecb0ab62692765c77b0bf2113c2f785e7205e3fec9e487672061225ea23839b1fa213262ad8fe0873731f4027844d08761322194d4471f290a0e193877907363dbc19386d30652016476588830f5e22049b597b90be20a6ca2386a105060ec43b38efb005e518c9f3873f0e760d1444b4ecbaf720a6c02c94471cde1a8414183b10da23be43b38efb005e17c41a4834727ce1eac9b58ecb28c53bee3bc8fe926863f8277cd02f0ac23be2765c73f0e76225e70c84151b891b0e3bc839a86530a6c02c94470da639bcbe0832910fe220c3d794a10d861ae444b89a58ac23b9a44bc6d300b24e0419446c38d323b2caa694e31ff50ca614d8059288e5f0402786d3064e0b4c4c683290d6e409c41d900c8653263402c94471cde5f0434c877b0d861ae444b832924011b0ebe086c312ca409a4c6c71f1319225e3b397c10ef21b0c2b08ef907370e6cb7746d3864e0b4c7b144d78e361bf2264c4c910760c3a24bc7790eb61d742cb83b1206d0c9e80f83271ec50ee627284d6864f3d4c26a844308920c9c35886d307ae0ee421d84431dae125c6eb83ed1bed0ee6124868d206a554476b8faf20050c9e124868d206a3ccc7a983b909aa1dec3bc97c10ce20c9cab68779112e1d6c2d58fee912f3e74221844907ae40041db89a50a2a3fba193c89709d240ec193844908860f5c77d8ed71f650c9e14d8fb1064e53fc818503b912e13a414d87790eb61d742cb85ab07623e8481bd49d114d225e14d87791f321ab481b8fe90eb61d742cb85ab076219dca2e944f112d40de7cc844308921d3c1db83d713553cce80f8f53077213541248e950d1a3cccbe090369e673a04226844308921ac435783d71d420cb47998e9ca06f40d47468e810ef240dc750903b0cee16ac3ad503b8d5a019c14d87790eb64e743ae50379d1a3a0414d83b72ada515281ac77b0ef212b4b48501f89aa1b141704fc98ef617e422785ef0bce3fa47e884ad27913f1e3bc87429f8b3b5c7e643278ef61c5c18a83269f2b3fbc7ea900d0d725f027a2c4e52aa13b86276955890fb13ac2768fd089af5544bdd43b98892110c1ea84d5053617bc2fa82e109ae21f434d86af0d6617041dc8ed720750ee6834844308920f5477083b9089a110c1968f9d1ff63cce1db8f3287731134221832d1e8a3cbc1dc85991bc53d1604883b70ffa2114bd78f451e670c746aa4ee1889a110c196844907aa3e547998fbb1f8a0ef42cc8ee09f5f3fac2748ea490fb0924224844307aa1354170868d09ae1dec3bc97c10ce212b4224844307aa21f44e78faf1f8e3a8480084e91fd13f1e4d583b7077a3cca7d7ce811f3a13a47cc487d895a112422183d50536139443e8ed71f6640ec77dc3b713553b5e21d8443092a1e1a43ecf951e663eec43e8fc88cef3a447f784e91fa9135e3bc93e089ab1de42218449058e0b4426a84d70cee0f5476b94df1df6112422183d50bde17d47a3c5b90ebd3bee27294b72aa2112422183d51df6139c7db87790eda1d74b918fe49df7112422183d50ef23eec3b6875d2e463ffa770c31d1a993b5e26b82d12f7e3d4a3b2cfcd0ed640ea33bc4d509ca0b4416380410886112476b889d07ae19dc0f785a92a5e1d940e5467785a213542728ed7113a19dc26b4ed789aa135c2729551115f3d5c43ac4e71eb51d962f7844302924bf233bd0371f7914167f784e71fa9135e16a8f6289ab0b5426a850509ae3fca282c4d505aa5f1416394e31f49135e26a82d505365f1498182d11f820b1c7d284d71e821de42ae8eef0636017c105827d01221a6c1d88765203d135e0318875076a511c7f9827d1f8e406226ad7c527724c0c168829b09aa135c35085051e7a549c7de45059cde1a842828f331dae19dc7a383b728ba09fc79d831d0ac63d1233bd4b727d23cea282c6a12a4e50f47e494b727d23eea26bc2c71e9d135614d82c705a219dc440936b09aa1a6c3508faf2f85135614d97c526061de428284d51cde0a0c1d888af09ae1af43b2c5b50ec9135e9dc829b2606511c14183b10ef2135c3b286b727d23fea26bc5970b56135c7f748af85365f14981944705a222bc7708fc50ac6538c7dd48af85365f1498194472772024477d90310ac64fa480044d58a0a0b1cbe293b9115e13547ce48af858e0b447ca88af20693ebe16384ad00821dec3bc82492f8219c47cc869704ce3ebc7458f0903ce502a457c5011139141614d82c72f8a4c0c3bc8505115e1af4a5b85b50eca0ec47d08e6f04fe0c7477585611ed522be16393108a0b)) (q (ReplayFast.packedGroup 6 0x1dec3bc8249095a15141648fd9202a3d443498ec5079e19c401a8fa50d361ae480c831d07363a54020806f0a02482c369827487370a9c0a080592a6e4f9a164c55b04ce113422182c909aa0cd61548f4e85930b2419a428d829e099cb1384c9004e0a3219ac2ad04923f74349839b1f910b26256814f0ef617e422785ef0bce0924164948d29461a4c1e793c9117240c43618334859321fc98182490592409c34983cf1f5639bc2ae8ef4859322049b58679029e099c38e8cb309fa14048048693092e0b24297802f097913563f3886489931decbab44978ef65b2a156c2ad092e16fc264876d1f7913262df8497055a132415686470876110c26a44c98eda3f3224bc4c91edd0c8e34f8cdc855b19dc36182ad0a3640e2156c323055a3dc2193c7790d7e0f343ae42ad8cee0ab40a787790a36125c34b869f0d421d6c3ae85970b560f341938f991e123cbc745806528a11a8633b851b0d7e3ecc33b814f055a146c24b8697064f19dc361851b00ce053ca54884126d60c9a34bcfd91e363a2c41993b90d2e1afc9f48fa48d2f1de43ad875d0b2e0f344538fa4892f0ab40a7826709c20e640fb95910caa1a4c21083cd0d421a5c74a8fa5054e125a350c517077202da34bcea51f660abc24b4677864613340a782670ef217bc2fa8fd520221b0c80786771e2e138432a875b27ee1d7233bc4cd0ef217d42f7931d1f4220d47454653996a32bc3a08c8c8b7f0ab47b143238646141628d8f5e86470ab4811874f06461b0c3b24327a0723fac1938f2689c3012caa04323a0461d9c81c42ad86461454156868d029e099c2708fc71faa403c2828f172a861da47de45058b123a2c41993b910f63cf466282a7057a3e849cf8fbc89c31a3413393ed0646145480844b38de23d9a156c68d055a05e42b3832384ce1b7a156c3230d1a133413385f90bde14646b982ad07723bb42b243b9889a10ec270432384ce1b7c28a8e9082f31dec380414f89ca55441338179029e0c8ca9a8676855b1abc36d417982f2053c19183b882f3053c19184e52aa221f474684e71d11053e19184e504ce113421d8041029e12ccb3e826f103209d434981791fe6141415680b709c3052c18742ad80da01ac79d8f9d088611240fc82ad1f7505e613384b310320104b3e814f00d201ac03684e50b7e052c05b8f570886113419584e71dde3e94803831b03f205e2259c32309ca099c226843b096602dc0a58f5b09c2139c7ab8e1f100a0c3a270c323029e01a400c85ef0ef617e43bc824909c23d8a259c14f00d217bc00c83230ef617e43bc82490966194c7f984e18d1a13843384653829e01ac1918f3b00da3e74133844308920ab47dd81f90ca50ab61f082ad076a0f543648c9a8967053c221806b00da099c22484b309ce1a841f083d50ffe1bf421d84491e7a1a5c79b47ff887611247d08f990d2f07d434b46fd876a0ab464f46a18876112432981f903ea3edc34bd43f0751194e19184e52aa21412259c14f00d217bc19185f909663d8c270c6af0ac905e67a08fa5088611240bc8fc08967110c226814f00d201b419580930032099c3bd8779049219c4135933b19b5053e020832309ca099c0a784ab0cb6198c13a84b30a0a1b6c80344b389ca02d4331843b089212cc28d9435204621d42558f56829f13941338041016611342fc814f18f20524062414f84ce010427280b501660c8c3bd844d0bf21de421d85ef0886179c22485f5049200940a784e118f205242df8f4302c207b40d5955b2aae529c18786712b3220142828fef200e23347ea8eeb1f7a3e843579259006a02f41528243298116fe133844d087609bc13a8693061d1386a1c949902c10c8e270854506463d147ec44e186461394aa887791faa0e6c2df8fe887371dac3b38fb70d863f9219ac767205d0c8e256877b0ef209241cd867109c209243bc877b095a0e6c33886b9079e1c2427684e504ce113422186531d023a742ae83351ce20c8c1548c888ca709243bc877b095a19c435c83cf04ce113422485f50082482c13982f10ca650e4a4c8161004a57f408d4653827240340a48eeb1f421c74154805f0df912cea4c81f907510e6e38484ed09ca05c634b86930cf2128c2ae817100a601e403d806f1cee3a047488e991d3e39c4350855b1d3a1b8c19184b307363a82259c2430e460ef4329826d8ffe0a120b8c6550aba1a5c3498679094612cc2fc843b0bce138c2ad883b0082012c023826d1d223a6474f8e711d3a39d41148e6d0aa25dbc2d3869d0dc6162429b80bd1cee3a845da8dab13a2017439181710ca520ee32a84e30aba1a5c34987fb1d223a7c2d387671d411fee2568267089a17e421d82490a9e02d4062830f004a249413747098a8a3d8a369c44d0bf211242fa8149029603140128f4302c250e4803454584921a3481a43cf8ef61de425690da85931decac08701060e14bc73680350511099e1e7826705923d8a26ac4950f110f3e1e78267058a132476b903889931de47bd43cf84ce0b143b68fc487371de42df426784ce3d3a194c77929bd0c9e2738e8a84cf0ca443f930309aa0c9c13386d305361b0c74f87671d423a441cd83b1079e1fec73b439b8ef215149a18e8d2a323a72194c4d5064e099c1948e891d223a94323974707350ca626a832704ce1b4c1948e9f1d221de43b38ea11d4a) (q (ReplayFast.packedGroup 6 0x21b445695c6895f270c4e386690cb612bc25889cb0e021bc47b2902d0bf91ea600c801127e600ca3cdd2ed0e051d963b289df0df225c23b2c6f10de625a238cc4d7139d1c369bf82dc8e131214ab746fd88d656f2369c6290c2e192233fc67f27691b0e17b909c8d730be4087454585f25eda270c5e10449135e26b86a123d9135e26b84e70956475a26bc4ad23c913568f684e723ad12f617b910e89670be477844a18d525eba227c9f30e7e26821dcd1d723ca13a483b41678ac242fa05ad7ad0c75008e0118784806b122c97e40238ada008c00f80351236185c25784b1016a035e31385fc816b15b401189c70cd2196c2b489c30e0212ca01ac20d0cb619b449087431ed9007e2a2801f00470ee401a8023089e3d7201ac4ad1eb6139c3508f628047008c25784b10c8219142fe4023889e47da00fc54509ca12b425586a1003e47548ec84eb20e6475c01180350c7621b43eb88ad28f24c2c4c08735016a07e43b691c6816b1bb40188163018e12ac25691d50942006400880b1016a052489382fb00c202f425e80d70f3a059c0b288f52f2623c206bc2430482035a01ac023003e12ac25691d50a8a1a848ec91d709d641cc27284a10032004445e84d709aa05248938061017a00d405a8903097a13848ae803112dd13862a284ab003e12b48ea86a123b213ac83991d709ae135401a8215293d12f63fe87f11cde259c06bd1b7058e469201ac4ab03f2029c8e382bf129d008e00f84ab095a47542a286a123b2475c275907309ca0064008872b21d61f5c3ef814b10da22dca4580b10c764c2c8ae81f909aa0dfc8e3401f8a8a1a8427280190d7213a427391ed20f21b0c8e6801f018e052c395948b0fae1f7c8b1886d116e18ec985837f09a9007e2a286b909ce1a8427291ed09d241e436191cd0032004487880350da6007ca45952f0162458c8c581d302a2008c436863b09c1008e25e881310721bf200fc5450d421ae427390f10cd2196c00f82f105f61c0c8fc401f8a8a1ae427386a109d241e40a4912d21e21b4c01a80230032004400f80d70f6e20dc37e886d0c7615ac4ec46fd915a12f4985868109811b4e334865b0a5e14dc38091f88d87006400881f9016202d40a5814905a20b2c878912d235646f417b97b68d73151435084e5095a006400891e709da19e483a91e50d7247240fc80b1016a052c0a4829b05a20b2c8769129234e46e473793052a551ae632d866d0e86151425686a123ce1db48f446a189ca198c32d86d689931324a3c469b86d211bcb004699aeee2ea234bc40d2e95187630e8638848b0914123879a8be311fcb2a45458a8a17c433ac44f0cea19de32291f68ceb3d7c7ae8627119d15162a286750ace273a2a2c5450c7621b43eb88ad0e5614dc4c046758c76151443684bd13ad19c606695a08a8b273c338856f0a8919c61dc85f12e9e1caa2a2c3b90be2273c2a2856711a2236c23386130e663b4c37885db1049192e39d97908a8b031c32580cd0a89192e4e786690cb6192a2a2c9cf0ace0ee42f88545042a186a2a2c4af095615442a2864dae2222d21dcc3b9095619043228f571eaa233a2f8c9cf0ade13822dfc64725411516adb89d689fb11a424d44e189aa135eb5489ea89ab235c452899a89934d1c4c044bf8c36233a25ec7d7115a51e42c4930a892f1cd40b18f9a889f191c7b986470c7e190c7ba88ce879f3f5c4c043b98956478a1cdc58909810c9e1db831d04fd0b260b7816b16b90ab66478b5702da2b8a146c13b010d0a2683b813f2255099e23286f30c0a1e020bcc6cf0d922f920b8c6e52d421c02027c04f199a1b24658404f8d961b3c7164005800a013c34c938c829f119c994898081ab18c43c2408b80b20a9c26b400581aa1c2400280d50ab63daa002c0050dda099c06a808b008201bc280920b02920ee43fd976d04e5022e06a869d000a1c6433a814f04ce1134221808b1d120b04368887f260605c426a8f9882e30c742f8408b81aa001433a814f04ce202404581791cda549474f817126d62204a5183350ece0c9c7504171829e099c7458e7509c23a4427e817082f3053c33a88090dda099c16094a311024dac0bc95251ede053c7458f01029e099c1cc865309fa3d7a0bcc14f04ce113421d830f1d363b3c7458eab07325642045c005029e19d440480d50d8a099c74294a310fe22440458179062a0c744328eb482f31a7400287190c99022e0a786c51d0a528c43f889101aa1a7400287190dc6099c0458711062a0c744328e808117099c0a780050e32528c017870d01aa220c3d7808b14b604fc43f88910d3a1b8c22684430e2215743f3831d02f1022e22684430272051c9f3808b066201540bcc8651dbd03561568f5a800b0ab41648fd11fee099c0028e8d29920bc47a88ebd006a05e47f9814f092e14bc14488370f6e035c77381491dda15cc3c29002800b099c7a88ebd006a05e47f98693029e1de41608141000a528c7fd849701aa14bc7ce828927a64f9a06ac88d0ace252a002c67904ce3d4475e8035029e2204441936b0f6a1ebc14684bf2aea022c17881d3000a015c06a8f3b042a05b4b018f1282f3099c7a88ebd0d26053c3bd81790a5e5604178839b1d1a0f3c7ce856727410f3e0a082a700b24f9c3d587a90f6a4c0c06b94471dce15847fd439b84ce4f42164c14f04ce) (ReplayFast.packedGroup 6 0x12ca76bcd3f1a5a2dd49ed8af289570da446f8779000a12ac1e383a69d9f004c00480f89d971c2ca3c4ec5834a0f9c3a9847d261d250e4a182309d7b0da4b084ebb86d210341d44eb58c220334a8f47c18eee182c3e04eab8c2205b448284b50fb61f64426885b0a7a17742c64ea58336428a750c12529853a7e2458123046d39b62458e6c9d3b12d48eb4e9b89064bca744c46d0c2e562474482249d2b187c24f4e918b0606f42dd4e8da75218da744d7a319e239aa742c6211f513a0626d8f84911b0b9c4464e7785ce4de4446c32b266622341844e75880a5eaa738c45b2d1d39be22a96b893a300142558f4b13a20ad47b14e6d8c5250ec00893a69c4f557411848f5880a116c47a4e1f88b210146d6d32729552206306817511010c0e181830508a1369e051809b004935ce153944699e302fc022801086cf4bf4146c433044d00a602a80290519054e0a983b306ce1f2c0d34007a8f2001c3954cdd88b656e498a87fe864f1a8c15283268023004497f4cb380225d6a657c0112e6d32360088fe299170044b984bf180223cd2572c0111f05070600881c095c70044a5c431380220c4a50cc01129011c4e00887128a4f00442934a1180223ff2504c0111f4528160088fb8825f004409743c780220f1a4c1c011130527fe008966c93f30044afe49f380223aea4f6c01127e127ae00893de804b004401249e98f0a38fa0a4c1491f8527962bf89df8c165342194c5ef0bea0ca47a349d99ea60df47b749d793ae276467586f119e1276637c86f31b59275e6d78cf30dea37024e8c77b0d0e1c021bfc00513a23df47c8837f1e092746791837d07023c324e7c6870e05272e621846517e1271e71a8bb31b525aa471449c3a7b638a24dfc6b5059e4e2a4cac059132908a6058803f045126ae2a394048a0b14147ba49a5882a1d1a4bdc2b5053a3e924bbc0051e951bae35680670dd525be0a5941c92db00fc03581e7016125a632a875a92c7389cae58da692af056c991894f88660892495c4590c0e411410d490582da085a478c2e710d2121c2288a53000201c4376808d0615237e008848705ce0da498d8f9f04265e14afb80252e4e5a0a46ac445086e0e92073c01101ba039a462c01101c65162164c2c915ca0fe457142c987fe101464542ad85920ab2446c0110d262232046c011011a00ca44ac00d112922fe45f9079054e46f245fc2c1055241ba33ac1832c0119b62069522895f16648f240118cea2814008864d095d19a622c97a68cc7048cb324011802226fa32dc45507ee123a26bc4572d1d12fe24595a2895f27e43c98a18803f18b401a4011803e19d400892ed0f0a12bc50c401989020062259c483269d008e074830880230044495896f004612cc25f886d0fae135c46284632956235226bc675140a181c25f886d0fae594c4bd44bf8cea18ec50244b391e224141aa88be804715ac011427388c652aa011c675140a004431d886d0fae25a200cc4092a71004633a86690cb61c0c2368663003200442599619097e1e14ad8802310fe02e49bf841524ca09cc4ab829d246d12ce4b7867509ae281431d886d115a12cc4bb896312da1cec4a793bc896719d4502863b10da22b425988df06aa2822259c26708ca56e44f6444f8e765e02011c65b0cda1d0c33487030046004413b844f25c648ec25992e0934349c415082bb24c1266e9ee82b1056a0a7491f496f933625bcad2499b92ae25ec1a78a1093334ddc133498d83f207b42de497188da53e24b7c6750f0925a649589e9175225ea4a7c567097d12ae22684aa8f371e6c380493f8c1615fc0b794d09243001418448e5880a547a467c411267d22be2f085c090ff11a443a47e7a46a0aa490a47a9ab765a6a3b2d74f2cdd157e856855f217100d609180348d431a843b292dd0ed249fa3b2c7670eda4a1a350d28525ce1dac96d444f8fce113a2afc4e7219112fe3b28a0912ee1bd44f244af8cd2196c380866d0e86480c903873b124112b6000871f1ec112ae002830a84db09b442340238046157c25f86a10ada15a43218647095e1ea446786630cb61b5c25684ab115e3d8a350c6a10cc619a438b84bf0abe4dd450284ad0c7621ac97c88e5142224fc1ad862112ae21fc4d5847d1db208c44ff81952eb11a86502894f0ace1a824a7c63b10da22b450889bf129e27a225fc5710ade12fc350c78b0d42273a25fc6690cc61c5c2b884bf0872259225fc6630cd21c5c2af856b0ae2259421d846d097d25963c295b0929f240c50c494b88c60bec10d401f9432007c495492193da1bc44eb4719800a113421d830a8047284433487190ace27a432d870114321bc40119202923711b424a490388b63b4a47ac89b25f65a3a350c4ab0d42478a46dd4ab02da52f23d3c7a71135135e27284d691af5cd443648d18b9a47da466d5c110d922f691d829d24d11f863f0863a9173183439f9320912f1cfc8b34881acee217c2c744d78ba6135a18bc365062d21fe207947290fb4c54b47487b882a02e243ac40929ed20ee234880490731864b224837a3aa16648f043c386ca0f9c3a983c2906b0fc413d92409027484c15390909013105c05c47bb8f763a9a3f3c73b0fcd20161b4840907511ffe22d923c8ff70da4204848107a91a8625691eb0d42139c8fe47e78e7a26623dbd1f30f6b472c1be91a88963)))) (q (q (ReplayFast.packedGroup 6 0x4f1a188c46f062123ce305873b0bbd23be2198f8691cf181443ec45b07f221f441848bd8c0a5c1c409d36521291ed678090f30db30bec17c90e48d871ed421695e288a70d94af14431a9f6123a1ddc1a5297d0dfe22c82f4866b11646d642f58c42181c0f0ce8d091d076e23d84771265071e31081898c0a18da07bc24b049a122c487401d803a239c47f401d86fe24744cb401783b6062400e84830902121423a84330cca19bc3ae8979132224ec10482e50496093c124833706762554470841512b203dc1d2807f002e242c0b1819907e6464c8c891971e6207841dd82f50fa610c200bc0170042079c0e341db803a12044d44189803a121449d801d090625e44c88189066e255407b833b11c1062600e8483132225e417289a308ba12044d483650412121423a80170042071c48581990312040c7958fe68313120c4c884811352242c0cc8021002e12140e3824b23060c6c88b40f7814e076a04bc321063a450200ec01d0876514c4bc80970cba0074335870301ee15a447940f78cba19bc3a28ef92055025e97986d901ee025c00e40f7882a5a9204bc9550496092419a897b1f110076409818908da11a404b86c31df219743378745001e092400e8915029603da0c4c0970d860934127845104920be47a4409788a6093400b8021049e062420b92f108d223bc4af8451041e24bc0e380968313114c409865d0496003c12680170cde093c0c4845100663cdc3a281450656256c7938fad06363bda0c4c65d0cde11b424987451e4e062445e8941083625f20c4c00f004207cc0c448bd8496092445e445392f2125422982490496266c14d86d98cca197436c48f391e6281c37a89e091e71be437989dc88a7204c361865d0cde0924229846908da28544ce890d128e184c3a28f13265623cc48a499d8de619bcb52962b0cca19740078249003a267436b8915015603da48ac2fb05f243f2409c6c3122a3bc405c846d08d2273c784865d049619bc12487451026250417c923a9e13092c1248f271e260be484982a72429273e32e800f004219bc12481db27de1d144e78f2705f246ca4e7c2492476273c8bf4ef1922a126a4e7c2f91e452456361824d049e24542288915092a0924125968d041a197400780210cde3d2417c894125e6076c9f78f270e8a25f67919166922b124c234824b0cde092448a899b2c5609241258ef91025257639e8ef0922b124c4ac895312821bcc4a848f3818e22d43d2821a902723cc409490f82460caa361c001266a1b0c14d86650cba092c12486d9276d1b0e23684690cba19bc124890f122a24344a3895312821d1439e86c2922b11b4234865d001e0084337897d09264fbc4ae8745122925f6335824b001e09343378249003a5a9479d962b139e03dc0a291cf235a46fc8ff832b225e0df418d897c92bb11b4234800f0042124c9f78f3d133e257478483ce8d871b0c8d74f3d8cba19bc3a282492849243e23684690496003c01082491e7a25744a0890f05b2076c9f78f4111dd3cf623684690cba092c00780210cde092479e82d903b6124c9f78745122a3c247a149158492509448a4f43879e241c4cf8f418cd619740b5870322c93cf6236846908a624344a389530c263cf43ef88b70e7a1e0a79ec9530c2619ac32e824904361c0c78041db849609240ed4f3b8cd6273c337824921e6473c8d68f012c5625741be91fe9e6f003c00b801d041a03dc0194f35849a093c235971d2eaa11424cec99d0e7a281a799c1f11d4123ce159829d213d239e479817511cd24760b5891c9e5f094c91b4f17a34255cc8de82a1235524deb47835d126d3c36335865d25da11cc380971c9e0b1564a3a4985814e2562461cfb52ce920fe23d893a8f6b571c98a865a86ff05b40b78914843f117cb5341c9827219ac32e824b001e005c1278249003a3c34797821f0e6a3ccc1bf83d503920e9c65783ab08d203dc0f390e521d21c0c87982f91e0907260e489a286ff072410f87351e5e0924bb089a283933ccc10f87351e5e3c5c786813904920ddc3da80ad107e07243db824b001e0084127818f118610cc1eb85ab07a9072609c82491e1a3cbc10f883f1e663c5c3da8735015a003c1bb8021031e007400780fb0a4a03dc30c820d0496005c010866f049e0dfc461843307aa072431793ba907f43941be90e88f6b04e47978f33001e087c41f952f04921ed241fcf330272003c00b80b104923cbc10f824b049e20fc09c94152d8e3cd439f8985021224d279ad12506fa4482799cf171e5e2562777c76923a5230e007801d01ee541c07d421f843e19743378742843f3cbc7868139001e093400b824f0492007487b8f6d23a23dbc8d780f71dde32bc4618451043e459c1bd895d06a2264a461c24b2386122424388c29e5f3c5c32e866f08161d14797840f0f0e481a461d6c72266230c18d897e9e5f3c5c2058ef99df23bc44cf4ef98e7a3be2793c95d0e7a25ca791c95d11de05ac4874f179e2e25e2777c20d1ddd3c6e39e91ae9e2f0d344aa4f13928e1cf44a9413b82764202786c9791e130924780866b0cba1c0a782c8ef080a2582780c2fb05ee46b277dc19103f53be639f89ee9deb10cc1ea4ef18e76265a777c48108da4cd2775c0a104c20b62773c28727213b8606780cd16e92ac69398769258d29ae5588a6b14de1bc45384edfa6d2) (ReplayFast.packedGroup 6 0x1d160078ae48383003c0e04713801e2b8a189c00f06251b660078a188cdf003c3894527801e149a335c00f142119760078a08892f003c502412f801e04ba17bc00f13fd092600789f883b7003c4c14025801e009207bc06328bd007611082230866005e2f093a6801f005c00e800f069626ea010c7eb0a15007600e80170cd6197478687030f0e092490191b305f2003a00ec01d002f24c400b401d924e26ec07b8021003a1e2412491b3001e0bdc17c83cf03b6241c30388e4803b00744dd4021892e007448b8955136e119c01080c70e561f7c45b95b9136500864db82490cde106401089850db23cb4465466f936e1974337824913261d1439e91af21ee0bdc0074497924e09243c48a152366003c17b82f9079d07263a988dc81ef24c407b81c908ee26a20e4c017137503de00b81c9137620fc24b80f711c124c6178800e8e1f11c438740eb81d61864317812506cd24be378814e925b26849389215055e48d248ec60526ee571a487c48b0c523fb4369413ba26a04ec87c4905a1020a9c8e243d3a6d20f4a477c269191923b6170804105b51e6602e80bd0f31138627093a691d7031c0a648dda3ea146c90448d986de58f2464c55d065d227e302873d113e20c2463c4110ebd0a3611c82370bc20a320e6c00d00120732461c6470a2a17423bdc21113f25e123a5cc9516c633446658ae90dff5e94b3744ab8de20f3a1e3c7190ef6121c9bc82e706561de44f586ff0876274421d84870ef239dc063871926f20b9c19583c70dda00140119671095621a43a58c93079e2d5a255c46f095523061fc81e091732534af24303800a0c0a1ddc47d07751eb630689048e9727644bb468582ea22e2332c20f26310e6e01c839a886301646b943f58c5a3a421c0c6852f3509761c0825c872b3e9c85442f588e232ca127c3f32acd093634387ac849700141ca40f58c02181466140ed86de06aca0a400f92f203b40074097812e455c18d926681db11acb8e824d04920c2407680f5123903b6235971d0dda09341248309018e28541e78926801f003c4bc89bb01da092c4c4874b118d092e1a2834711b103b6124824d01d9003e00789bb12f21414477400f92f2092c17a8215049e093412488dd001e1bb44c088b50f4a1cac06386650611003e126821504924bbc00742f58cd619741268249124e11ccb8e830901ea1c02127c24d0492008c4938249049a008c22c824f05ea0fd4b478829105a3ed442781db0c0e5c121fac0f7125a1164124824d01ee24e4461890d12650bd622c80f704920fd449c883f1f6a5582127c0f7049e0bd41fa840111d5093e124824d0046141400783e1049e11bc478843085eb1014476424b92f2243c12580f7118220fc17a83e1130a255217ac45904920934011848f10523ed417a48c184920934011892685eb076c17a893881db008c076866588de003a125c90f049e0924786892708b223747da882904960f84461866506ba24dc4a896cf134d199646084131191092e332865d04960924497835d2dca2302497c6650cba092c12496e512a1237646e835d140d2476335865d0e01243e1ab88e1049a0924011890f08b2249a487c0f712760fd6124824d004609241fa89272d1e20a47da8a14804711cc01143f5849609241f482a505620fd44d48f791eee4c6c4d1490d890e5832076c66b0cba0934124830901da5c72469d1c111a50ad614e82b524c123de1f183652dc123be2418f3491a7448c18e91308e970d741a4897e8aef117c348449788f226421efc08321010c460f8842283b700745004021925e125c2348960801f268c010800f0322249c77c865d0cde1d2cb6689f4803b076c18883df003910c620283ed11ed0f7e32e800f004219bc124818b1f01007650a81db003a249a188ca1503b6249c00e8a1507c2076c493865d001e0084337818b0e8624744878ed683b70c444778927086210340ed83e108b21974337874307be27bc309848f10521f5c456821902c624744b5869906a2274c2bb88d287bf19743378743062223bc4938431081a076c20c83e108b2183424788290fae08640b1891d07be249c18888ef08620f84206971f03b711d4b3081da88630f8477c8459121a27bc218847508f6598449a490d88b224344cf96772d921f5c2169560921b116421896a908ea11ecb30893091df23bc1888927128224344a389532d52268a4a9c3f9132d251e30984590492123c218814f2a3e20a417d8fb51e4d24364cf83f91282116424788290fae24324a0c47508f6598449d48ef924e23bc50a492f88de125a00ec95d003a3e6a48ec24f0492524a48ac57f11012436b3b89ee9217102c77348ef941a0d4c4778497849e09241d3c3a7092e0e92477c46f12f10f7e4b9834b12a50c46493890d0cde19943ad8a150622092c12783e107f20f5c47789a28623184c1268249121e25e41ef87d7115a1cac4c08831018e1bb418889a287bf1164125824f0fa220a4b47848f127611d423c95c507ae0f7c4c8890b032a569cb0581e311c2268c040840b12a9243e22c835111c2243c414968f091e24ec23c95a71321243e45695b713e9243633786650eb6249c22c824f049228544fd89a9121a184c23b87530cd2547c0a7843110521cd439e87d7134651e40b183ad08de25e417e91b0921b0fb44d448d391ba56dc46948ff824a)) (q (ReplayFast.packedGroup 6 0x27c60c181fe93df1bc43798d1e93cf060407797b29347268c73049e3816e42124d1c9a31661278623b8de293bf1de49c949a3877e268c4ec84052e3e39224ecc47b18a5268e9ba89a28fbb185c3ee47998f221fa2251c4a30f31001e25180068f23128c3c8480b8946202a43cc4a310f11e76251879c8f2b128c3ca49a3877e2af44d183451afd268e1ae8abc877f2cc41df89a281e703cc32e49c58de214fa4c8c0cd1d550efe4e28e0d132215a41df47cf8e7639221dfc99113aa27642b68991157a56bc0b184831cbe38ac1ad83551236332c69983e1127a3a6c173936f1bc636ec3e78365077d27664c8856d132256bc2e789d893bb0b5c05b49d99872313c62086f1188e4e9439d84b5252614e494749d5957a397c1a48d8093a755a49d29432939f478c4e6c64723ad2726238893a938b264446f8e0c9323264455e89c186ba397a361c3f70d8639224dec4791b0126464c88e0c932f11944cb49bb8a56523a4dbc479043d269eaee88dc9323264472c8abd1c8e173439d88a50e8e47ca4c8c9a726ea26424d9c4151d8126a6788875a934f39844c88abd0c0a12146c0863b10da22b44188dbb25e60d0466549a397964f6c724499f88c21cca4c8c9911cb5265e4918e0093232cc47308abd1322265c629899f2ef6268417386050c725c4c1ab886b0206332c97c88691222378a4d0c3511a65267e4c88e0c932f265c55e492b925604f4b8949979b020d1470649919cb62af44c88c531662265c730499da68a21b24c8cc5313223982446c72700310dc69998309111a0dc418149978c42265c6658081133a378c0cc93ad07de1f943e981e2933b18140e3886d115a20c44808dba932f1814bcb81c71bc621b420788ad106256b46dd49919b021814b8d8abc92f7248c59348cd8c0a23340e34973ac660a4403b94d2902b1b2cb1683fd102924ee30b9589044a0114244893b017e50ea4b0c7410c16581200bd449262658a40c185e301be0c4c00b843d02c21c4a49ec481081e246a1d3c46f04be0da41d340e181c20c4a494c40503c1248eadc9365093d1ece3eb88ad0946119c309947904363b4c0a880310f65235e46b865087a323141e8491fa7525e9a48cc4592479242634a84c292031024ad648fd8e6a3aea384c459034a188c4a14609890a18b4304870891f302843ea8099004923a631682f7047d238e26f8f8490bb02fc0fe8ff1007a0092424c183124a58a446281b7012607f2008c12b0021204e23995d48fdf061c24b437b86f6472a251c4a3142d182648393a68947128c4fb896110b25d322c9c583037a05fca6741b5835606d4462428d851a047608e8117004913e6245812f046d13c608e965e89df12243f744a98c0a204c41844a5890a005ca6a43c584f60f12251ca03094a27dc2b689cd142e24a450795b70952128a252c4ef13ee085430b94d502c6285c252893d0412188c2c944a5894a27f2254c8ad1091129e0b1883a894b15c425388e28947128c2528990894f13e42e2856911f2129c4ea88fd09e2212442c896113c5129e47c84ef09f2171425184a7095224042788849103e182448f958b018e14f430789f08c13128c25380cd0c2214f2254c4ef094612a430488e910ba16340b195af123225ec484491992c2248a474c8f909de13e42e284a3094e212c42684f10a7a031c066958b11d123e62b484ef09f217142b684a3094e270447c89c50c1227244b98961123221744cb958a9213183427c85c5094612a42c6816d1211258625184a912c113be27789bc89f315b450789cd0d92128c25284f8932f2134063853c89df13bc2b489e692eb0bdca6548e18a0a17f23eec4730fba037c11280ef11c1214639f91f289df13bc50744f18946129427848258ebe2372338c4c509860024bb644f9a3ae47b427c91e489df265c412867113e21b2425184a50c1225d4277882110a1265e2b689cc932705ec38949758946129c29d853d0dea031c3ee897493231b242774671925219c42b888e29313185c23987dd120e0892412c45b0c1e2092440c73f11012616214824e93071d7c0e448258946129c37888251da525fe1f6971e92fb178c7c249738c26128c254897292f7184c25184a90e76162a4b9c73b12e629a249ec93d11be24a2338c4a3094e3fd4308867092f31014b8f45938eee128c25484a70c161cec2c949778de226024b9d5b30fb125ae22d847b2f15258639d860b0b15000e00191e292bf11a49f145918b22175c2ca43018602092a4aec32b19b5256e4ad929b09d24ac24adc4ed09d64a2a4acc3f90d85255e7278e67179e5aa46df4955890e592a4a9d5c713be22d42ec884f093d25461f683f307ce2c0a4a3c45b1dd240724a0c8c529ce031214fcd1d19d62db4b548d2481230a7c04845138086144ca63418b808a5acc0c5493b8c5207049d3493986ee1cf43a391d0926f188462640118c5e149430c8497126a110c21d93a70022089249ac20d12ae17f2499d74f14d124c62398226924f10f499c426d80ce09b49f44917922e249c56781751631249e0b5816f1755245e5c28b0502da368a3bdc14b007a01a49fa81db12dd09f618d805f04f9003e007877a920f003c67848e5801e369a470c00f1cd9237e0078e889197003c46f48c5801e2312073c00f01cd00460078010907f003c81a42f5801e0bd23f5c00f1915) (q (ReplayFast.packedGroup 6 0x17663188d7320361764678860712561164077878d1ee64c6cb09835d2f4e30825ffc477184917666b98cf10c0e24ac22c80ef08de584c1a28c032f4e0d5c5ff8bd906d2102c12f8ea7074a1cd40b192eb0fb21f5c42d886d1d72176424f4d7985ee58f26b9d37519e21164b3491510c7621dc417848f06ba0d141f68d509a4b1acc2de4d1f86ba0d146c54cf1816a0d745e94cdd96a23a145c04cc986ae2d8a659c64d2b6d313e303892a9757139c8f54ab99b8a3954b3b8bd4938f1a3436b47cd868a35e22d3d74f2ced152eb34841f12a2474a2a4c18d033e45a22a1c543157509766268c1b18be256c57040ef84ba02d4b9e974d0fae22b40778c4f14722ae4b3b8a8e8a8728ec54896a9158d097612e862b016a177c2e3850517561494a808f730e8e481c4ca87cd2412167c2d385fd23d6152c2a4854323c6271c27484e7210247f436f82d506191f363a392070b8e32cc8f58eef03e207dc0fc835d231e45a48408cc909d602148fe87cd0dbe0b348e24cb38e8e481c7b985250a0a168c777854b196643e2664cda50e7e3892659c1f92d752eae5d5825c960313ac96244d38422557a268c043009a07f212eccb30ace18c465985df0f1a02d417884e5031a45a426d91eb00ca210412e96d680cb165c26884d30d520194580425da6d64e14745825d23c655948d94cb38c62174c2ef4c8b883e254480b4a278c6215ea0cfc19f146a289c0b58a8a98df11ec98b4c4fa7ae4072586c4052e152896187830d009627b2511c473044917c66408be10be2330a4a8ca2312a22892580c8dd0b56463a567c25f25dd289620283f91601288e4a88b0d07fe363a4cad41f1b3e1cec6cd484787c60782117c3e9144903be5518aa92b8e2a1a05ac0b501de4bb442396632ef25ce411748a78bc65482423d739187222ec3d8d779045f18dc43688ad15562b1c3c98aba81df18c43c480b501de1ec411740ef89b603bc2ef47b18c621e2405a92ed0f6103be08180b525da5ce40778acf2ef218dc43688ad2e821fbe5218a410f26291a3d8ca2323c62ad455d84b5155d03bebb880ef0bbf18c4a1440ef8c621e2405a80ef045f1d1c62740ef820602d497697390fde03bc06f85c709ca18c43c484730b2e1ec411285df0bc61784aa940ef816a0654077822e8f63241c3a291eb231e01a40399081238a1ab44538eb7108e474c3d88399132a46ca620ca2915762a440b78c408fdf1fbc3a386310f1202d4627d3d7240d31065638abb12a62a423f7c473044202d497697390b8e040c49885e30bc21fbc2ef874f0b820654117c22f14911fbe0bf87ee8bbf2aac5148ac715761cec20285de98732aac5148ac71576337454e47c1acfa206428e442b88561f022c7c73b0b1d288e2398a2307290e46002839081df037c0774b5787ee2c441f18b0a95cb3684b1f8e189427571c59543f787d60fdc6ca495b82de254a2afc95b0abd03be07782f693ab1794062496b8bd63e123e4c0df04851f0e0dc866c8f2322d442781c687831154b45424790ee20bc98b4243836e2b92082c0df13a902d6106863125da02d4310901b16ae041412197152e2618dc084886d10ee22b44178247080a5e5c7388ded26363632123cb2b0f262cea121d2ed2e2a30e2082c0b516ae11ec31092ed042a18c42cb81d314025c5462083772626060c49296290f12178c2f080df22d2009402981b7231e054462785c72e2618dcb9f810510d621b443b91e3102e22b4417803902ee1f0c3e48791034e090c1238a1307da25ac1e04c4f836e16e403781fc988302d45ab8c3988f6188431b886d10ee22b441793171b721e4c6e24b578c62406c05a862125da08346ff86030c7221ac43692f9115a3a146b18c39162e4eb46e9931b16ad30e69768bab8c621e24aa291f696af368470495c71c312c9e23985e30b0624c411280ef031d1b6603796bc816b2c9c36c8b57175659a4318841f016a101480b40b596222c2c1f1845501692eae5ab8e090c7621bc3d187d310da203cb348bab162e374c1f9837706ca05bc39f841f29fa07943ba8387195a01fc362825105c52eae36c8da0970b10fca3289ec96af2b3c593cc35189a18ec43688ad0f26317a58cc1b72bc12c1626f85bc95cb06b40124ae38c061cec37893bd116222cc45a885b109a213c31985db0bb214fcb0e8eb8937727b4228445386120c34343959287cb0f9422946d98b26512436c849703860bdc4f689ba959f280450cd661087a598c0d9812b0e26264cb1e467588e619d250bc4812d352856241891a91a318c44684a11802a00240c74a0f85ce0e3499f49ff885a5b224eac0ef0049268e9ba8c528f9f5d3cb2e44f98e7e05bcb7044e19cc22af44d184e10f9e13e24e0c4872c3513864d18abd09c211ac4ea963b1cbe0d6c66549a186ca0f9cb6447cf93fe26846998bcb0f9e3b424d0c46d2c7626846378355199126861ad834d1a5d13e64d08e0c89c32af44e08e0c825f122c17384731402138427c812f0626525497e44e1835205ec2704a0d88be086a504ce8525f221ac503c6210ca1281603581d0940711ac99e45bf8b7e4a4a500c4732dd527fe699833b1b0127f620d891a93f7037c2f1871306260582405c72d0bf91e763ce880a81e31f5c97b40e18c5e03c430c8011298603841b349f98d960ff43ba49f7a8c259724fac4651245) (ReplayFast.packedGroup 6 0x585437c85db2b3939b673686310f12152c70c8dff174e18ec43688ad12ee385a6a5c4591a9539b65938aaa9c032ea46874dad87e65d0c7044da388ae48f26c7c46f01e135ce22d8d4b880a5e1a66ec7ff1bd5310622b97a68a97164c2a54bdf82da366a5ecc6c9096a13ca2c9c62d0b262f6407180d9023a0bdc11c4bd98c5a164c5ec828d05ee04740324bd988e2061c1104b27808e0d9c0239766944334f43788d3e93ab29c451087ff14c90d9ebb48d6280cb4bf421f89d506cd011e032804711c70354aec456389060b9c4718f850ac6529a56fc00115be5e12527cac71f6a28ea078c8ad01e1289e35985b6930f58cc4c343cb80820f2a496c9af25810f2e01f88d52949011e49683cb01aa011c52f8a270b8e47da513c6df23fa1b2c562498d931a490c15390a6931b0af4527454988ce1266310892287970354496804700ca11ac4c68bfd090212641e58409164e15221e5cbfd0c562194a5883cb0b81285e0c69166931b24b4023863114be26345ef85d2931b46ec6d182a70dbe146483b40f1abbe03c24c3c8bb29363a2a4b3ca9d2f2e28a2496c06501aa569403280d510f6011c62047a988d6581a1cbd387072e0c2a023c06501aa5764023478385820a9c9304301a89e215a023c0470ace1ea436f830100ca11ac06a80b7232a3c0c02392ed2d3a47148fe82a912590c0602385670f52261c032846b01aa1e0c8ca963312ce1b7c180498781aa5ada4b3c0d51b1d24b6b81863b10da22b45f4971b144d1ea603280d52b4a1e0e02385670a9f03543189430808f019406a80b90f065694023920508d6126c240848508ea4d7c8e2831d0a9e040c51f8e731815153e89a813d027e43e4840854f03da07e44b5478381aa0194235849b0902121423a80b9008e1e0c902935f238a0c743d4810327f2420415380f51ce62f623d4d135027a04fc87c90810a9e02dc9e7851712d51e0e03280d508d6126c2428481017210543c145f196c6335c2f8872a8e2f39b42de469d92ce1a7418e89868d1f420415791c48be332fc0668b628bbf090c2ef43ad8dca1abc38b43758d1e0eb2057c6ad09b1011e2b080d500ca02e40578065008e106ca0740af80ca11ac06a8047232a02ba180c8bf1ae502be02380d500ca512c9a180af0ab6263405c40afa822011c318855b0af6171c28e84cb009240f2023c0d500ca11ac2f880b9008e5b1421080af29d640949e240af8be2011c18080af016e145c2ad80d500ca02e41ba80412a1a3a021bac0d500ca11ac3d4430181aa019450b903d008e035403285f101723adc5fe842106ea0c04242973b117e352a1bac04701aa17c45fe903d018e24b431d8cc510da1f5c57487ad16c5011e06a806508d602e402386af05a61c5c1758f68808f05c42f88eb91d9e031c03280d508d621ecb4980b91d6e1c646d68e01008e512c1ba973b19b936b601e8dac9d73019406a80b9207a11ac16887a9a7fe0c222f8c06501aa576c23594110be24f1435796930e2e0bac3728eb9061517c603280d5142e1ea4a25806501aa576c9a18bfd0be202dc9e784db0a2e16f22f8d5db117e17c23d4c06501aa576c235969302e21ea475cc25f0f075c543c147a980ca11ac06a87a89d6f00040b48adf8dda337a1c3ceb715be306462583ff02de1cfc1c34eb790624ef439d8c109903092c1844c7fa3764794a7f91f097bf145c28a88be944f2d5464395b7190117c632680f5144e17c45ef971b18fe3adc6434bdf97be2f9c75bc6f12e5532f6343967882c311140b089ec997332e45ad93db19793aae5928c452f2e3772748ccd714ee2d8a746c65926953a2e45d927711d13a26744835b0682362a744ccd506923222740d44d0b7939de3a386e09cdb16043ae4e5984be391e46a93248aef39142bb8dc499bb18ec435886d25f21f5c66e48d9861e1a4c38041bf837e23624e3c2e1138e0b62712c13f224d337666e872b0436117c6e24e0185ba5ec49bf4dc7a26604fc83f4dad85a24fea131c26305b9369e00285fc9b4b18ac9d381bd092d1e0e3c1971b04b91e0e3c18afe9b4747b415491ba9b1f5a740324d7f85ce11acaf3935c839f073c83b49bb8caa53c21bac46b090a08dc0de837513751cc62fb87308ac7158c76f4d7381ea352a26ac4d523c9352e5f4971b19113506aca830c99e34dcca0185bc98733b3ca0e4b238c0a180c5914bfda6e658ccaf782912c824d523c1c63b10d64be43c18621275a35046a5895b1aa51e0e3c18c029757430c09f9152960b15542fe4a4f854a4282038d40900e22c12513cc852e362f92349c30f0d260c2233dc62b0cf6141422847318bea1cc422847b1804a0414062478398122ff44ad8ad68cf71cc42db85bb09be4df22efc5c71d010e0e1c187828bb30d940b58f3887031f4ca6c40b5975647f2032c065016a38245d38cb31c3108be13d8ca281df372c6e484b51b8d000e17891b306120e040014065816a1764b9e80652cd21ec2032c065016a1764b9e80ef18721ec4492846f2cc2598c21f849704d25b02032c5df0c62551405a80ef0bb2177cb9e86312a02289c272944123d60194420938504ae08bcb3497790c6e21b43eb8a29147652cc55d425786ee0bc414d825f2366095c087867b23c6143c8fe4a1f94d22aea117c42323a6293c1178a1e872b130c34a839492570d741a283571909)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14560a980031bfe311423d8e8a87df02041f781e28a13071c9b2826682a7054c02380031a4e3914232863b10da22b4adc8e3882a7054c00f80031b1113969ba81528007054c9ba800289b71a641a98e688647116c39940038646000c5704379a67e11ac1738c810d264d746a084210e020b1437284b286470c8c31080030c062c5c59c865110da22b437b8b3a8647000c0a986211672194443688ad0c623cac569897716750c6620a962e800718ec001804706460c645fd835518b90c8e18c800302a6188443592f9275a011c18a86310f0a1c1c1bc87b9259215ec284851509ca136c28b929d25aa4ad4866867906461a7c1368081108a499444182870da2335cbd48c768f732884b2686f51cd11d36bb98aa88a7f006c0c743fb890e4f8a1bccded2c9a340a18cc00310da22b4786411186a22dd2001c319000604441bc43919bd60d4c5f6438785ce008a1bccbff06f10c6655681111869000e31d886d115a203c08880030632054a1b8c4f918990c663018f050593121c106847305ce03a4011933304a2001418186ed26360d8c1c341978232047c01241118c06188431b80030222188443592f9275a37ac0cb83531a0621b4456862110d64be49d68deb0c061bdc43b882f02a60b9c074847b0cb6364c1ac93251939065e088862110d64be49d68aad1ba50446503815300060444310847b10d64be4119810304ae180c0cb4257890e083423982e701d20dc49bc411180062ab40a98a0710da22b408841979252152c22b8d3e8223121c1068e1915ca585468782e712920e44011400380063b7c0018aad0632281a001caad02a60b2400186310f1a322c8fb85d30222108c60e91d2822304e418a82570fd21ee408981272269000e31082e70c6204e418a878d1916281c435886d25f2207c9d680031bd6374c1ac8c9e800711bc1bb82f10c060a6c12f93250616031c37680030fd21fb43dc880706be4ba4b89853f032e148c08842c982a62ab4318901b0f1a3dcc98d82c905ce243218cc86b10da21dc97c87d7105e1d34974831916ea10141fd474d9c022e9a26bcba91a1e52cc69643fb9752135c5d342c9884a474c16483fb0e993cae2418f138f0a4dc2556c15309062ab406a93709dcf21ac43692f90fae4eb47734aad9e262ab462f4edfae9e3b7a556cf1317aa3c4c0a98aad0c063bda6c9d7971b252ab64808621155a3712793c86b10da4be43eb93ad1d523652791c0c719013c4e0a986310f0a5764ad884690e0e480c37886f913ae582c5b84f118e7a5812571cc5f18ba11b45718c4c9d031bd4ada4d758df239a22a7c19907e6389a0a9c54f1aea054c2a78e808c9b19341334eabae9e594a740c047156a0cec6934c3f924630fa0a9c153110a153c6c4d715188a1884755863710da3914456963f25e236c2670cae12f062d422a7cf130a9e3c440678ce106aa3622670c6031d01153e789854f008e339467386f10c7621b445693bd0e763382789c1530a9e3c4c19d8f13008e34fc791846d1a7a2b8c6964f238c7621b43eb88ad290a2dc437893bd0e762dba789c04714d63c4c563864d2c293c4e0238a710c7621b445693bd0e7629b2788c63b10da22b42a78f0d808e3c26563961514e53c1662f961517f53c066c6961519d1153e2b7854e8ecb1d945704ef998be306cb558c5c9063317c4188c1a9def2cecbcb8dec9de72e64bcb8ad29de32f54b0a8b749ddf22b46c68b812c2a58fc67480f11a913ba603e82488ecb2d443b28c1a9dcf2e645d48d029dbf2fec5d48b50911f223c06680cf16c9223e4478a2e9daf3b8451d80d314e53ae619d83491a793ade6aa979718153a2e7228c450c42152a3d8c9ed0f61271610896da89f3101427c470988fa1c224c9c60f13890f4600683d08ef71deca1b45d98302264a1b3d76706cd0e7e22f85d887230e7c1c849f1882e27c233ac4190ce909b6356826c92bf12044af4e6d8d0e4d325ffc47b17fd35ce02384e092170b9c4344681890e242a1cdc6810735352e09c8eb699034cfc17384832f0a11ac6404b278c563c124a1c47b12852c8e38c8ef28f8f0fcc3b84037806e1f1a156c1d30559232e23788ca8f4f188c3d34a3f88b224a24c0c47908f6302a411c47915051e764918b2a8a9718142a547258c0a116c0f046ef88ae24a22a5c45b125112ee303845903c1054e0a984bb0a962bfc3778c0a8def1bc4b6f46ef88f628fc310863910ee20bc32d886b25f24eb443688ad1aea35546a48d8d06d2593480e8e7119d21cd41f084011d4e322225dc1531ac50326395898101a2032437786f70f390c6622c92eb03ae5a3a0a9d715063211e40a9854b06f2188431c8877105e10141a38e711cd10de66b98c5e86335c3c2a596511bfe3864b268d0f0c720c6443688ad15ca5c6c55586310f1215bc1bc44b9897612e43ce43799c1237dc1ca946a8633152c61a41539646152c58b8ae10b2e2cec23d86210c7221ac97c823110ee20bc43688ad2e260434104877708b61dfc738831910461c941bc815293ab3744b0a8cf68a9739b42a5804713aa5d9454149d5acd2352c302854b008e39b459389d5105222b4b6f8a730df22ad24eac33913a9352e2a58b27158d152e73681251176152c6c68aff22a235ca2a5ce6d08f23a2c6b98e8b1cda11e431887890a96352c5ea4e8b9cda0d1c59c4e81ac9a) (ReplayFast.packedGroup 6 0x17842f681bb12820bd211bc4570c062764494421b8222180c13c861f0c6e21ac43692f9115a226c10d8237051729cc19c8a82846f13c41b48f0106720cfc69f8c772e0e102c7fc8735195e045c11b42798c062af469989bd02ca1bba0e0c4e502aa014c08886030382187c31b886b10da21dc97c880f105e226c13c8a910cb610b427c8aba84f309e41458123046d0a2e60d865b085a0dc213cd6fd04372fec19c8c0a8383044455e8d3303825bf44ec41c182ca115c30189288223180c23981110c3e18dc435886d25f2203c42c88ad1136070410d8abb0496297c12bc3591589092e1b4840b04be0e944ed8ea68437086c12b82c90495095e0748473289224c411084f10bce05fc4f68edc8497302c19f8be883830444301861f0c6e21ac97c889b10da22b40e0824b15222b1cb558ac48497095c0918ef883830444301861f0c6e21ac97c889b10ee20bc0e08a911046196a0e0c1c10cb611e411fcd8d12b235f20e0d6fd1835044655e8165038204446dd821b19960d6472f421b81d2102c12f932511aa0ba43a28095051657ea0e0c9bd13b2048c12b4165adfa5dea088c65b105a213c24f8e4880a7055427280530c7621b443b87d7105e3fd4088816517321ffc5ea41658272138431d886d0fae3fd430187a716a2187c9ba8b810a2e1532029c4e502aa014c30181650c3e18dc43688ad1de20554272805302ca180c30f863710da1f5c24684d682cb2f2cba88d3280a7180c02981650c3e18dc435887725f2205c417889b0382086c51d8b5117022e64173848b02460fac23b819d0656595c13c961e843718dc43687d708b252ac51f84771bc1070630f863710d6205c23c81c1085211641278b98838311e44944165979627846f183eb066a3922029c57700a608fa064d7852635014e301861f0c6e21ac97c889b0a2e21b4456836900a62d445c08bd50cca116c3c086ed0e31014e301861f0c6e21ac97c889b0a2e21b41b4846f091a18c402984bf0192406c33240c986d236341e38c8880a71164301861f0c6e21b43eb821b018e21ac97c889b0a2e0da4237858d00a611bc17389210cc9014e23786030c3e18dc436886b25f2226c28b8877105e10042c684590fae086c0639785091e10bc23a92eb02ca058c103886f0f4622b46c6898f1dde5c1c3c08fb50e6e14cc134824b29ea0ba42be81c102c2014c06487510d8e1dca2c6cc5f268a302a28bc369067e11e428b854b17a9145e31b886d0fae11bc22c92eb03c2058c1f083a504be3a4225fc36916a2317c5f483c7881629da11fc369157a2f2c28b8c53091216346c082e70cca048c25f8869065617bc1e3823f0d7655aa2c6c4791c3e39222bbc6030aee187c31b886d0fae18d42a686030c3e18dc43687d70b1a21ac97c889b0c621d94091890b0e960d642f84635952259bc51d45f19b8659bc5e9458d9a9259bc5c045778c0636ec5e58ea90fbe22dc73096ab1cbd153630184790a9a187c31b8877105e196c51f8b8c8a9b36ec10f8bca8a431cd4b8343a9888a10dc1d4442b88b61ccc66e43c586d2102c7fc81c114a505560aa86310f12078e27288d0839318c4a15415582aa13941e284e10a42139430181c903c64bc43af842b090a4bcc46e85238ea6327a215c6030da214c421584152b5a3adc3498c4c88572fa4bcb8c9e83c7072430f863710de1f4c04083ef080e078c215819b184a24041a08c0a87df06741f741c98a461d7c0e48ded09523652291c61f0c6e21b4456886f0fa6148c49e8c950952335a291c081080e10ac0f1819b1061148627284e1158e14c455d44b989c212964c18a9c878b13941e28ed7094a2f2c5ba861f2c9a2f52252d74f17521eb469643c58c060f146b9861f0c6a21b43eb886b102e11ac3188785094a21ec43a84b90be20d6c5e944b98d2252142138429049e37b2252c4a517aa12a45c644a5a90a15da1e2c60309ca28ec55e88fb10da1f5c5d48a73147623ec43687d71d522a44435881708d628ec5638a4f268a03c412f8a8307c2102452f83c5153910ae0f281e302c60654252415589ca153437b96671c2e25240aa8d0f2c9a38620aad6671c1a3a840ca888908665bf46e981250c0618cc43688ad10b221ac43089b901d210ac70c82211c12177429085230de23b4c3be816328ee3acc2c684290e72014c3aa8155097110ae4568e191c123b4c2bf842a929313942a686f72cce38343018e17186a3a9421387331c311bde44284e50c623cac30186f70d3e3adc3498ae2908b5e5c6f146f78c62120478946d19dee317a2a6c54d0da222145d388fb10de1f4cb7e8dd3033a36b2368c54d09ca1b422a6c60309ca5dec2a686370dee21b45d38e17115a25dc70c46f7aef61bdc422888393063092422c6030c6e21b43eb8ea50d263bcc7738f27084e3adc791821a8def5dec37b92f10ec91bde301863710da22b43eb8ea50d26109c37b8ed317aa180c7548dc51202363237bcbd31d524bc46e1454daef6180c7068bcb18a61944435886d25f21f5c9d68ea91bc64bc46dd4239847215340a6423789124bf411b85e10ded1ee6091957f1d3d0f160ce875307891bde27881bb118a49740a6803f04451b963af81c91ba51b464428e0c8d3f378cbcb8c528d2711fc75244e58006139459245158c020782272c4e50a2919e622b845519d5145e23d840506fd)) (q (ReplayFast.packedGroup 6 0x6a40d788c507a20194389428d868e370a0f1c8131d0628040bd85e50519005e00b81e30ad61dcc08b970109e31d7c46e8d550ea636020f1c017091a18c43c681e3022e5c043af88dd09e2397c6f183ed23a6106428b8cca89e31d4c1a38dea822f12241b49665081a06c49d784f1022d078e24686310f1215ac0f1476586720d1c69d411b88de222408d843d2ef9005e3b2801715051dce13c8afe8ecb005cbb28d730c3e36343aac45b0ea3248c6be474b8c0235ea078c75311e5005e00b8345151e116c19c8a631ae6187c4918a8a802f03c41a284790e9635cc00b861f046e152c514474b891a0d1453f40f1868a2b1c22d973d08f20a2c6b9846f0c3e248c84a886d0e4a0f840788a348e732f5469f965d158d1cde078886c8e673b1440d87708e2b11b4b79470b8f0a5bda1c4d5c70e8205d41c442af8f16481a0d5c1ab2d3d0a86150909124660abc90942a3801a00240e842a185420a8c15d909e8543497c15090c685731c2c38a82b70572431238ad0a5057649ea385d21924620b0c84646f7809a131a377c2210c351b4672692848d8f039477e46c39cca0d64668442f8d8610bc6c1833f19991b0e6ae8e0f0686329a337c1270cde0cba35bc43f088a104c1ea469f83fe07ec05485ca8d2304840a6467b83f6029caad4665886a3bd2331c0a7261918d63af89a71bd1128e0a88173094517c629588e88b1b046c04e858c832751a40c98f0e8bdf02a47a64117822e029c0be81fa89af0b9c26b88b88bdb10342a6412385ce048a146c0e9023a0a340d787b089af11cc50080e90442135c0bd81968b1f0484012411b91123a8421f81a9035e0c4c124811a8b1b3a8409281a9035e15f6124814c89b70b8c26d82d888bf117cad4873f2c41048e74f86630916048c0d481af0f72092426b4533850e1f5448584130a6515de04980248a9b0da4a2d4533823e046477580248a2f1b2c8fe84f98ade1b7a26dc6b52d2912fe0ba84be89af029c0a6431f8f2a0c7a0bec17d030a009225fc73f11ed123e12f84191c8d10be1ac8347190510ae174811a88530fb438443f78afe22021e4c68510be56aa1e3c57f0b1d0f1632485570b490e1e9d183b886f31c5436088c886572b3458981751605014e59b8b2506562ce459d805306f256bc0b1846d0c1e2bcc19e8aff09064fac1f0834f15d224f49798b112c122c2a1bccaf30d322b4a029cb251672014c2b88aff069228a2029cb3b0c1e15c456f8387267e0f8402983790fba56bc50e8163078a2b6439e95f115b60d6c49e8ad4878b4cfc173848308d63a6c1c689d115a90de69ba8ac880a72cec2b88387267e2b7c17384830de211acb1a83cf143a031cbd1935d06f2014c18443878ae22b7c1738483167611acaec8a292c6a2b4cad7891b078a0e1c3f188ad2d560d6c5858e9b15d10f1649e835b15d10e1e1158b111db22cc4323850508a20e34abe867a86eb3504222837487030544003432b86562cdc58b8b3906ba0d4c51495e915e50dc63c3920286570cac58b8b2515a62ce459d86992c6a2bcc514834715fe0b9c1ac890d15d10cae1958b37162e2ce41ae8a292b4e0d1c57f432b964a0cac59d8b1715a62ce426d86f115e60f3c1a38359018e2bfc9ac8ae886572c5c5698b3916762ffc5ab892e8497092c75442c7858e175cbcb43038ea6227a17ac6052dbd0b261648b8702de2ed2164c16b02da36aa13cd71504f10b1e23e8753093909e601a84e504f238ec722909510da22b43c98e3884f300d46ff8e4509ca00d471d909510de1e8c13c8db11c721cec3e392f11bb909e627280351c7624fc71c424f85da0092125c16b0e1508de1a38345158505965fb834b17c905561b38a7e82531024a79411181025382029c3c9060500d62728155006a04e4270863b10d621dc40b882f0222014c20283511a0611dc4c2965680a704440aa803509ca04e4270863b06ae21b445686030f4e014c0b282371e0a11c4243820d06a231dc1e2868102520bb4b3586b7135108fe17683fa846f05542028155006a18ec43b882f0222509c436880f091e0d442168cf509f234b20b2c11102aa5d9c01a411182aa00d4272813909c218ec43b882f0c3e0444215813586ba39a2088c155006a139409c84e106ae180c3d3811102ca04d40e0c35d19a905961ae8c5c8223014c2398155006a139409c84e10c760d5c43688590c0604441a28c89049635f2088c155006a0d1411f8d48806b014c0aa860309ca00d408881650c3e18dc435887725f220bc44d81c126ea2fec6d18c248383454410d83eb0381086e68183391aa9070630f81e102ff115c22d8d3e82cb378c69983eb08ae059419c8d8082cb27846f1848f104e4be448889a28223180c088816502fe138454e861f07d618dc0f0886b0852205c127417f88e603a40e0861f1d4a18dc43b882f0436512474182210bc205fc08e8238843730943ff86d0838303a42398de30d3e0fac730944904421ffc0b1817f10560e04146411182ca0fdc088416588ea11dc8a88bff153a0b9c09180e90f720cac1c382c70299044630181110c3e078422d84551b8904466dd86c31cc100d602981550c06139408881c10436059430f863710d621b497c8861115a226c784803517f60da41a58be908161a04529874f032a4c7c6264165957a34cc0b28237006b048c01a84f11d3e) (q (ReplayFast.packedGroup 6 0x54f202ec419014e097c760824d09b5001e0038e5f0466001c1a38e0c8063181c23f8621214639cc31b805d021621b445681a6800f08cc1f4801705de0e04003834708fe18845e9860709765c4c85186370216043443687d7251a4bac01881510ad605cc27240078c42001c70a8ba308ce248c7024007846611fc09c8ba70c0e428c739810b0ad615bc02e86210c0e18dc43684a309ca074c3eb800702a251e470c40078c0e18dc43687d701a226c40038e0681a31b24303863710e2212c43688ad0fae18c43c795b7136a37f446b80d1096a2f64686831f072a0a6c36f929a894722b46fa89ad034f214c3d9417387da074c0d387cb14161e52068c0d102e6085a1f4c01704660fa41a38c5c87d3005c61a438187020fa4387894d04f22cb41a38b1487030e0431884a30f1e145428b95090e0e480c29383391a5d149e4f783391a61145e23f8621068e2cb42a58e5c8a2b188468389971c15128e31084a307de24940c196292a125c5407180d9118a090c049863703f621dc1f0882f1ce21d92251c6310f1e18841f78925030658a4a8488492e2a038c06c88c50b8e090c049863703f642044368419115a32ac36f82c123f90fbe2b584e487030e044a68c35068e11e456e8c4912f2316a1f4c94d0e1e13921c0c381068e0ce45fb438198620cf45f742ef89c2011c0aa423382223522113c163044d068e1f48708817b11f431086050c6e428c739886d03461f5c3d980bd0e5506262378737031106d61b48471030658a40da867a835f181c23d862110d621b497c87d725d208cc97584a32519044608881af1b1a005c60582ef0c420e044a683ee87031884ab1933b09e210f41c083ef9702119c3a84381882e11a40c197b30cf60364071824285df06bc17780170e7106be00b8d8d181618843aa80170222363460586210c0a18dc43688ad0a2e060c0d78d5b129a3c846b985311ab10cde02e83810431089e20b8469046208cc0ca810303f619ec049809d088a531464641c7881a06e43ac83db0d8216f20cec4570a2904460888d48822f0694bca4111802e045c57f83ef0ee61ba423481c71ae6187c0ce811115962bf447d979110d621b439a92f90fae3b64a3c8af502c62012088c19d0dd2071c0238d7308d2066c113848106d21024979863b10da21bc3e9833714ee28bc0888b54866f2a040888c86844f066c31881cb2312159c2e8419d8dd2071c0ce8ad6838f11a429386210e260cdc30281c72f2e21b42fc8369081229dc1134337866e2a02374c7391ae63c8430f86e902c618dc435886d10de218442c88ad0fa61d2c3ab8afd078e2bda3abc6e903363a94b4b84270eae1da47598d7c8eaf4c843bf8d7a8e9730241e38c028e73149c3108ce91b165ea46c6471395f62bacbd48afc858f066c16346e98c0a1d2a2fccd5319b214246a845279812301c3268bea85df011c97884f08363040c234848106d2257c00c87fb05de1d5c2d9944328221ba44f541178362045a28bcb792b6e356a139c45b124506be6008621035d06c62b58772835f356c6b097091245045e0aa8631008e50aa00bc117002e06bc6b18baf29ba13c20d7c017022e06bc4428d62835f045c6a481af022e06c2113c51716fd06c63b98aff03624bb40cec63b1ae621b42348b81033a0da42048a771b19067643588610c3e35f40ce8d54836306c41138a61157a004451788fb10da1f5c1398a7a8363089c0d8863b10da1f5c5c0965d19d1089e5418047044e1f3c674422788d2089c5c0451796fa19345b2433799ce1f3c5bf41b18a4e145c27841af822e005c6b14117822e22142fc4117835e011c19b81171ae653743af88dd0ea636520d7c1af022e2a420d7c1af066e17e45d7811709c21c4c30f965b19e906be2fc8337022e06c420d81af0676318a389c33b16cd1b9606680cb19d517e608b80171b41166e5488cf50f9e2e3219bc117066e2c2c6e28b8d27b636e22bfcb8b2cb633ca19bc1171616005c08b8da1002209e211dd40b142208ea008c62f08da215400894e48363121448d41af866e0d04531419d8afe06743a9859a823728b41338a36822f005c0d781b1110a045c3188dd32e023a843af8e0d0ea61e3470b92d303e2046c19e8d0e836306bc00b871303610a5e3a98a9c83632aac2fc8739008e11bc6b986e509120da4b32840d03623b1ca3787eb2c020a5a39cce171a1e3b3470c45f98bf21c4e242933a8bf32e9ca848aab1c3237fc704833b0a6235cc68743d193aa37220d7c017035e0f4444285f88c131cec5ae45f9962e09e43878ba687a306bc00b83d1162e0f445d382791c32385c302863b0c9a21b468788591e4235cc0b183c71c11054e11381528a2f121420497272cbd089e30c94d50c12089a1e8c6310f0a576c5e9834914750bbe2fc82ee835f06bc00b83d107df15ac13c43d1910a2c5a0d7c017051a138447d886d0fae06bc5638a1f145106be30388fb10da1f5c456886f0fa606bc1a48b391c2e2b1469e8e6908ce1caca3c877f0f02031c0b187350dda20ecbc98deb07de33520d7c1af2cba099c562428d808e085414683d11a5a24cc57943d1842a011c14683d116723b3451443d187a22b1455d8267268e09ca1e8cecd27b6394a146d74f0e7106be30f965b158d005e0d780171a9106be00b828c81e30fb407841a9824a18bc4448ea10866) (ReplayFast.packedGroup 6 0x428c43687d7048a06bc19b41c99a7e038e9ba81c916a24dd40e4827301c632cc49b40e3ae0618dc9b280e2821b5944086427383924dd462f41c9ae0605cc0e482852c4a1194310827312462e7a139c6210c6e21b445684650f025e043bb886b25f2082423d97130e4a4ba41a582f302060654304881d05ca0ecc13942858c4218dc43b882f10d64be40b99625174a115cb8992e90696040c0ca8b6105ca5e9c5cb41c983925c0c23186210c6e21b43eb88ad12961e020e4d7030392188431b846310d64be4b8992e90696040c0ca891f1bda0b9466b41c982e6589470c419d8c4218dc43682090eee119c4918245063d05deb818bf302ee22d43d281c882ef2cfcadb8bf880af23ec74a8b6e8057015c9ba802b01aa069c3108a408057015c06a8e1902ee1884302863710da22b443592f902e600ac0ce828500ae18c43c48d0f2f021cd41558925056e07e48fb42b7850a060c238955b26a20ea421e80410cba4e3a155c4e11db2374a142c18308e20da4206955a833b015c0bb8621033a03545d2965b1a1906760bb8621033a596c1f442738e762e4a0cec62105fd05de02b937502e606740bb96252ca106765f3834d17f105de0b993752c4a043661589f517dd038e07195b70219015e0bb80570c425c34bae8285080629744918a5682ef015c310835706a231d41398c6c80af123402b402b805605cc155841707c218c40bb8621033a4c4ca8485ff0c6e21b4456828519561e2484091f70b8e15dc0428aa90e9a0bba142c6210c6e21dc41783631ce25d8a0cec1770c4205cc155841707c25c0c31b886d10ee22b44179211056e32aa0bbc1730556105c02bd375147900ae1bb81730556105c270840d26ea0c5431887890ebe420446e83e103a647dc18881f7231e45a40a880570b3200ac8f59369238a0ef435582850fee1f140bb8607057903d630f80f503390ade687834d155503d607a8c970776329207ac61f01ea11ec85181e1034a0ada0cecbdd17c22f5c5ed847703390d8e310847b03c20d5cb8642c3834a250a15ec61f147a18dc435886d25f222b476c82bd1b9637442278cf6857b11ec3928530856f115c63242aba6ea56b415e81730c621e2484091d3183a0adc0fd81950a960aac16191c506c647f22a5c0f5214611f464f42b78c4205cc0b1818503065c0c31b886d10ee1f5c456882f0a960b0c15b91fd2a3a46ca2a5c6211956152c9758351044d0af6ad682bc847f084c11f42bd8c621e2484081730a9a4dd4b8186310f12474c51e82bd0c4218dc43688ad16c6335cadb8cc48aef15dc557401bac52542400d958503a1069e0d38aa88aef0d5c6fb454b98ce31943348b528a632a6c680834d193914a6687844f1c11149e6f089f51a05145e626953f17f507265a88a492ca62fea0b9c17309ca145c0e4431986322cc206ec2ed023214a406e80c482030404afc41738c62145c3c681728a2f0ddc00c80d5890611a406a849a856b0ad43f344a7aa2e21b224ec60526ee4ef21f7c35118e50e063c1947086c701dc9ca43198b2e1d7c9fe88dc849f093ca5342e588165a1a163c7170b71072e2348318806b06948cd4019806a4bc400c80070b2e005c0e58ae10b2e18c42e69189034a2c4208dc7e11db1006600380350466005c00c40e39892099c5f9401981c61a4c08d84810032180430385ff29aa2f1208dc0e30d2618041638de081c709e4085909510da216462f861f19c2313449183c708ca058c7908bfa806b001c2cb81c88033058c23f861f0b2e1a4c0cd85d71c4e12741f0874f2a725dd49c84007800e000c31880192f1a00d46b9856b070100661198017000e000c629847f041211a400c8035082e038c6978e5d05ca1ddc34c8bc7030658a4063811a81c70cf469940358a5e00d200cc0170466001c0018c53003238ec699847f0c420d8c303971b157a038c31b4019802e08cc003800318a60e0469983630c0e0064204884516610066231847f0c0e1884598863721465e5c43681951bc61f5c240836907aa006410c86bf2922129a1b1c4e12c322f2a17fcd3f06c62dd208dd61508ca1be417f4003800e046c2978003082e18c4a3943638c9634b2113ca390a2e28d208dc11b04660d8c2b58e430ad6089c02e8343197d089e19e8d2681c721b43eb886b25f2118cbbf8219018e089a06cc925030658a406c80e3118a090c04981fa86c7001c1b1811b002e08cc1f797030a4e5c6c5624527ae36011c19e8a728a2f27d451643ef808e18c498995090bca58a47c58f93289650443c287432a61046e1b183ef02350fa65e289f516e90a365b497a91bd5046e0038233023606c630286011ca9046e272828d008e11fc310971b1ce618dc851886d032a22b42828ac70236083430c81b112cd0d8e00b83e906c5145604e857687d30fa42b58c4489b7241c10144a39886272c61f43e9988a011ca8483e8821b04345a64363802e0fbc1b143e997f629243e78b5086c7011c5fd8c5f0c9a317217fc8ab1166207440083631f2e0bfa01ac03516610e0613c8b20863f119c3108e73214618dc9b3833685df11c4272818304425c3c4928df915421cec424894d118a171c6828093036e37bcbc081fb11620f8420c87a30eea1b3c65141a794ce27d4551418989760f840c441738c62159ca18410d967e099c5a7410b8c0a180462540d1ae4a)))) (q (q (ReplayFast.packedGroup 6 0x311471d831f021a38da18fc3031bb90a3601597030436059418f83370c420a3431b886d0fae22b49958ab8851b059410d802b063e0cdc310828d17825ea45e1428d82ca086c015831f066e188422e828d12462f22146c165043600ac18f83370e8e0c0c146841106950d8e1fe82530d96486cac6927c86971cfc31887852b4a4a141fe8b62851b18841468b96866f18c419b8c49069e015c5f043378b4e2d245a68b4f0c3e5ea218fd703063e18845c684630c6e21b44568dc52b72214c6da431f982e30646098c110de61cec30f849c85db15ac5de4245968a30ecb548c368437086c1228d0e851712d4aa34245843609140b2802b0c625c3c19b8747132a47cc14585c705da188431b886d103e21644569615063e37d2176cc3305da309a145c21b066e0914b878165051618dc43688ad2c2a386219bc21b048a05940158c291b3237e4310845d124637f2176d6151166213445a884f0df20bb4b26862118550c7e7038d9f096a1cfc3a3858b0bba14f429d82fd0f124a8463e923a86071cfc1f3873285ff1cfcb6a428b8c3e1884616421b85160bfc310860304360c7a145c2ff05160914181431f8516091a181c02b0cf233ac68e8601047d0bfe14582f382ca2fea177c1b926190bb630184b5093e176c29d42e58c3e230211fc47b047d089e6e282271bd90af63798e448517091431887892b360a2c1a98d7485170d4c7214245848a18c43c6802b132a5b5a122c28b02ca09145fd428b86a20a2c2b5802b057a2aec161c621093d0af643b882f08f64c5c54842b7807209043cc81d8855712c474a428b8ad605941a88a48850b1d04ae393cd0b2909ce70c8e092d523682133c0a72ce5086e10d8638848f00ac67a423f8c422302113c3e30585086e23d8246836b05945a841a98056306a0d3ced7156904360868dd882cb05940d39375157634b419d8d7c803b00340c0885d0039069e0b281a703522ebc7ef823e83530594270861f26ea005ca6e891d0c3e37b408888a3093d069e10d816583520592088c73f022105960d38165175e4dd41138e0882cb06d40d381651c9234b430f965a844f34b419c8d7c82cb069c0b28aba836b2f140d3c165034e089c01581b50fae21b474a937509c22ebc11fcd632ed22aaa113c16504374dd4bb3828a836b59dc5488a1b19e9069ea6e81a7036a2ebc5d341b58c5e069c5e58ba71d2a121443593a710c206540bb8eb2834f4dd424681652ea628ea0b2d6fd02ca4dd40d38885002e15ac7048d2d1bc238e423b83e315d9069e9ba801702ca59dc3eb882910da15ac0d38e95002e180410d81b50c3a4c2210dd669002e0f0410d41b58782353419c8cfc82cb22149ba8164834f22140d381b1ae0238320d3c02b1bfe343c1e48da082ef1d4c5cc416596ea2e9c19c8b8082230f9c3b8410d87ce0c0a085c1270299015e3c295a480570ddc015801702e6001c30f8057021a0444a84810b0c6e21b44568f05094504465a38b3f13ea2d3a086c173036204340b283770056044423f8057000e187c0b98637214621b40d288ad02ee060c41c817f07a20ce40da417782ee0ce4133417796e62dbc3c98b6a821b05941bb802b02220434ba283452eb904361bb8173005604440038165021a10341b480570c3e5c6c11381a71d5a0ce439a88bd14e105960bb837702e606c4015811108fe015c003861f0b2e18c431b90a310da06540d2885902ca058c0c19563172e0f1c5c9417782e605dc0d8cfcf2e0505de1bb8173082e00ac088847f00ae001c30f85970c625c6c8518227032a060ca8497b313e2561413985cb015a5e7a086c10d0c02046c54b83451b95043623f90a32e3604340d283391525015e1bb802b000e005c02b88fb10da22b428b8c5e80af05dc1bb802b022211fc02b8607000e165c0b9863111f6428c43681950fae22b4bb5833902c605941334177842a0ddc01580070c3e0bfa0b2c4170d3d015e10a83770056001c30f801700ae0594231965b1486248c523416586ee00ac00b817680af181c1bb802b000e187c088817308fe05941b4840d00ae06c447d90a310da06543eb976b0672058c0d38469111906c64fb8ee480af181c10a80572e3621b4536964914e1059623f860702ca23ec851886d034a22b454d95b7152d0596303971a821b11fcb8d90a3034a299207ac41906d20a1c3ea94172dce009408c82ed10d1038e2388419047e036600294f281ab11dc611402b82e6038c015817f030620e4086848d01aa4dd4318878f0e0e480cb0980d917ea06c460e80f506b205920d8c17f0832474cb8c8c410721036642480d90b8e106436f91fd0e3e0592015d37501aa05cc071818308e200ac20c81b1184a4dd407180d5021a00ac2388173030610640d884772e420a14085863706a25de2142c48d10da22b41a887ee847f106423883690faa08fca0b8ff90049043606a937502e658940868c3284e750040fd42678a5238620f0ca211a4d06d6680879319f506c61b487270d0105fe20681b481ab05fc06a826703620d2c0f042678c425d1431b886d115a385c1338e1883c311ec22b86212e26428c0f08103032a0d4c0e4417f8c4203540bf8d0e848b18840bfcd2d1a7e05fc491420986d2294a0e4ccd507da0b946f540e3a6ea038c5fd80e316ea038c6968549039106be23d84670eee188410486372e26) (ReplayFast.packedGroup 6 0x25c475d8521155511961238b2515fe2824514445d842604da0cec47f0339115e032810c889f4bb408643ed89ca011c08640d588f603521ecc4a91ae50f4699788dc833b18140ce43c3ac32001a1bfc4a9148d0dee9bd8d2286331ad41ed4065863205ec2ec80650026041218cca010cd610f4239822113f60892032c62f030205ec2ec849700c90076b318a19036600720bbc17717950bfeb2996771a590b961e18a9c851b0d241aa835b18c109e6a119591044508c68d4837b22c1085e21a83d883c70cac0d88bde83931d4c6e941b182d605bc5cf41af8c3e127c300873f295e5b4a091c56b000d032607580078006001c31080c909ca091c0b98b07165e11844bd40c9800605cc1238b0b0006091c05ecb3b05562caa018c45505c9001e001824715c2000c27282472dfa0c62001c56f03c6000c00380bd2c4a00c205ec10d000e048c00181e31bee30f423d80bd0a660dfc1f68dd6817b38cc1ac8cb6800f000c0f1810d000e5e246eb8885187a046c13c8031835e36a2003c0031bee35b41a38e328007043431880032d620434001812303c60bfc09c8007006218ec43688770fae20bc06481b10cd226e405e8e188363181c6e9847b251a4bac1ac9317018e058c64f848f1b2903260f18003021a048c00380310c7621dc417886d115a1f5c36486310f1a14140e981390a661b7c227902101924c6c6d04031821a048c0f18c350c7621dc41783590cd22fa42998c24800f181c70b8c5d2e26188423d90a3020612ec0ca83f9080607246e1400383c600c4086978903620c54303828d0d9218ec435886d25f21f5c001862108fe39cc1188103032a001c0a680c7042e28340b181fb082e106c1a18c94800f029c78186df063646f2001cc2507a2306c003800313050f464d08c4c851b078c62e8deb023609e41468dc2862b08cc0dac5a71af906c6442803183c604340e98139036206d46b18e171c3226e40188c34836b181c4c081b5046606240ce83471cd106d64c083f907a212ec3108c5e836318c43c6810d036a0c5470c84a903610c568fb810d036a0fe479991d2835f169c71441899836062430f827881930c54303928d0cd206bc0638ded01923712227c10d0246078c9958e1918de317a215c4171b1d062661a8c5f183626040c443e988f20f4698b93152c7d0f1e20688ca83c704340f1846b07a22f4c0f1810d08d60f1c1e8c9f301d208844f383c9829a05ec129858e878f04340f1978917320f1c0f186310f0a56945ea873d2c7e22c45b187a32f1d0f1e0f186310f0a02e420b8b8c876718c44b242ed8b06177a0f1c1e3021a086e0748473044205ec50089f304a61a4401241e3974e2f4c10d81e311ce2f520f1c1e316a1086e5e9821b05da1884328886d115a240c5ea421b821a06d45a841e3821a078c091821a850b182c1424389890e52ea071c18301c5054e236815282ff25340bf40038b2e000a18fc2331a890bfe178810c85e7074c0b9401986ee006213cc377000d094e06d842a848f074c13c421b974e0d1c5c041b58246005a0bcc8e5260200920b2cab1240104360868d2d021a05943108247123a34fa0b2c2f3021b00ac10d8179021a05946dc86210e8e06d420d89711caa149c1f38938836b11b401596f31caa094c78d416582f20594626410d82ca05e4626810d0c4206d2086c10d02f22aea129cdb904a633120dad65b178905e60b2802b02f21d1c0da82ff0b8e214217fcdc508ca126460d428b8c560b1a0dac10d0436059427081b50516119430f89228517317c74a886b25f23b644b88dec836b043427081b505160aac30f82fe8517138430f965b17a906d630f802b036a0a2c4f2817514750a2e2d38a38836b27d454741798c02086c0b2817908da0c7c0da8c3d0c425c6c24f886d115a54fc6b5963b069a32d20dac31f00561d1c14586210c620e2439f81b487131804319886d115a54fc01583551b810a2e015821b02f2059460d873f0712058ca6a97b30c32031c14585db18be585c622428b8c0218cc48e886d0516310a1c4c95318bd0c7e0868165005629245488621123a2b1a0dac785240d05e60bc86011d5606d431082ff123a2f5217fc02b13ea15fa0bcc10d02ca00ac51d8463149218840bc8923151d05e6300817502f10bee17f82fb21f50bfe25e922c848b136c10241798c42129c31b410d843605940158631021a586438387852b4a1c54122862105fe0c7c7ed8178863f18c43c28fdb19ad0bfe31887850e0e00ac4eb9202848b18c43c28c1b188a317c37c8f2f17d105e6b268cbe821b00ac3188785021a05e43a3920703531cf439f8e5482f31884b818dc51332370a086c21b0c621e14ad2802b0e8e04340b282ff082206e40d485ef048a1b7c0bc8c5f0e7a4b6a17fc02b16a2306c2318c5f17d2094c6068389189906a60b281a8851b169c729410d843600ac0868603063e1884146897105fe219c73083919caa0d2e1818dec85ff188417f431f821a0594bbd964d18bd0bfeb268dc4851b0434301816500560d2c1468621063e0e44b268633179221b442c82ff0ade2ec21c8d64d17850a36146861f1692311cb118c50851b0a34b268b4e851b180cb26828d18950d2e1a58621063e59345c5434b9826187cb268c18866f51a46ca431f8c42235a146d6592b55043610d816500560a34b0c89711b62)) (q (ReplayFast.packedGroup 6 0x36740018345151906260018db2803f000c5468d91003e3052032c065000622940a9ca4507762a62032c0031b220eec60a400780ca001c0a988df02a905ce001833b19fd054e0018007026b165ca6e863482471e1c3a3899525cd019603280068237000c76d40bd8006399a003c0bd1302001c1fc811b068a5c7c6be411b8236185c00380bd091a2aec4f28163144629fa08dc007017a26041fc80031f1a004208bc60b10f9043600195f281c3000c70940bd81c202f408680072b5e058c4f28d7c821b038405e800702aa045c6ad40e181c202f408d80070692394c08695ae8237038405e800702aa045c1a48e04822f185c2398225021b058c4f240e1817a001c07095af02c6279455d40e1817a001c551861713ca058c112847302a902f6001800713d2000c39e8aa5148a2afc55b83032b8e2a6445884810f4627e44fe8a588057000c6c3401180062b02003cd8d046e001c01585690006393c4b880108057001c00185691c25007e0848192802f000cb7b4007800e2b1c69f833b1b19001e72a800712e20d2c62f4011800637a41818c58800f000c23983771c2237f4ac4856d1bea55a44ca8747096a16fa001c00726ea007c0b98011000e00ac23780e1017a038400f81730006001c01582e72c4a005c51d8b51174e1e4417a86ed159e3322070c0e1003e05cc00180072c4a2b1c62f8c4f1c31038600b8bd4803f048c070801f002e166a070c117021a007c0708dc4822f007c00b8b8c821b005c00f800715222e346d08c4f26ea306a00fc123003d03860038d7308d602f64ce88fa803f045c08d801f017a5d3c070401f82360044086801f04e5045e08d811700220fdc2548e54822f046c00380bd09c2045c07086210fbe22dc09a8393062904d65098b3a821b046c003810d002211ac1fb88fb133a395208dc017178a2f544ad82ab00222b4a08bcd730022005c303863710da1f5cb3794132cee067cb2d8aee803f115400b97030c3e007c23b8846817b1bfc05e40e19ae6004400b97032cde0bfc51440bd87ee2caa00fc01717320fdc6f04017817a038400f801705e6091c60d8dc30a124bb467a41118a4a501a070c01f002e0bcc6e240d986ba0d4c539401f803e067400b40478a0a156200fc01f002e011c55d895b158d011e023835d12b639a2064c1c114bd011e729835d1575007e00b81d3003e03241e184a9077e011c00b895b119a3132064c017003e256c704401f9c3211b41d98006802f005c00f8ae1017b4dd4003401f802e18840b98b0b167611843ce4019841a060c20694f3000a0fea00bc019000e0434097801725da311200bc0190022187c003810d025e0b9c00b86030c7221b443788ad0f46007c61a8c5f05ea1bb40708c1b159e00c61ab8be8803f0434097962512e2306c62681111849006622780172e2a0064008861f003e045c6f68ddd064637aa00fc019000e0434239820d003e00c40c1931b081a0362018c35d1b85007e23d803100210066008861f021a11cc00380191bfe385c70c86390de2267c435886d1b424be445681831db24ef447e8dd28033238c0864017802e000c0b98b0b0786000c0038b3b017a2c5c59888e7003e2b8200bca29000e005c00c962515210066003810d025e0b9c2398011041a2a445638aab0032060c45e8449000a3c7200bc007021a04bc008837f002e233c1724017802e001a00cc007152229241fd811b1539005e5148abb155604343008455025e08fc5244011821a000c6b940078032001c00b8d8b002206d45c040118192115c5418aff048e00441ae8d62808f2ebc0a94007826a006400b8007008e256cb058bc4826b006400382470022006400b8047000e256c1f48e08808f011c09c8019002e001c09a837703a6091c0c481a51ae65c0c5ea8eab1a7d069637f81af17890626242861908da4d8ca6a8855047504d602381351c31011e00c80470312221400c80171476169c55d4189808e001c12380110031011e0038019002e011cb818189000e06762b58246831328ec4db8aaa808f001c123801901d6001c00c8017155611e4b09865a800f0674023800715a600640c48016833b006400b804701c3043400183d8808f001c0238ad30032005c2d38b2a808f006400b810d0006011c6b983450339011e08680191c32280c023834119ad011e001810d008e03846b9419d95760fdc51d40e1a9ba1292003c019002e0384003844f16560aac5988153162e0ce49768af2800f038400c8017000e0fb425484e081c308cc00c80eb01c206940ce4233800e00640ce8457034b0d14514419d8c5e386424294e5274e04ac59d8313140204320c4d6a9165500660918019033a302a00cc19d031200641198ae10586306a0c4c233034a06745a8819d021a35cc30284a9212a062460d842b10d906960ce81a50032097218acc5f0587256c62641a5821a011c6b981a5033a0d1461a8971110508ce0ce8c5e834b29240cec1a5033a0c545c0419d833a0694b81971a833b06942a18a8314762b1c1bb82f3033906960d282c3046636346be82ab12b635cc0868afe8587119474292f910d6113c00c82c31b72233472a446587da1384b8a971b046636341558d7c834b069455d8ac7089e0064514895b152106961f684e12eba119455d8a83158e04341558e9508fe11cc548886d2146060c45681a5153a) (q (ReplayFast.packedGroup 6 0xcb56442f800610ba311c0030d85014e00180528c43000c4f4461f8006255a027c003009d18760018e3e8c33000c726460b80062032304c0032da1181e0018e3c8c0b000cb4c460380063732300c0031e1517fe0018af08bf3000c53e45ef8006338a2f6c00315f1177e0018d848bbb000c73145db80062a922ecc0031a9d175e0018b948ba3000c6c845cb8006379a2dfc0031bd1169e0018b288b37000c6bb45958006395a2c7c0031695162e0018c2e8aff000c62a4577800638422b1c0031bf515360018e0e8a97000c677454980062c222a1c0031b3914f60018dbc8a77000c587453180062cda294c0031665149e0018ad08a43000c59a451780062c6a284c0031a6d13960018d2089b7000c68444bf800634d225ec0031a5112ee0018ae68963000c66344af80063242254c0031905129e0018c70894b000c5f144a38006326224fc003194d12760018cce8933000c5d0448f80062eb223cc003171111960018bbe88af000c660445580062d7a227c003197510ae0018ccc87db000c52c43e9800632c21ecc0031ae10f460018b7a8787000c6c143bf800635721ddc00317990ece0018e4a8727000c6f243918006315a1c4c0031c5d0e160018e6486ff000c7204371800638b21b5c0031c390d8e0018d668697000c68a4339a6ea0d146a3433789a21312191ce8d26990c5e1e891f2862b1724101431392161584b5f4303a10207548b442ff8f0e56bc3c242f58772051648b9160817f02fc0a296a285e73b3c63c42e58ad24e92161c343067e2a9a067c2c316a6033c5ad42c38196033463542b9938e1b7a155c4332a250a8603784e2851f000c6f483e71b7d09ce20d8015013206dc77d41058272038c00384190cea060c270836b2c52280406f8105048602640fd425d8c2e3b0a127c20701c1091e3578388847f029c0a59684847712bc46e423780062f3a103c237040e39840018e5b17960fe499588b7105e4efc458881118a657146f184bf1c91081e103823717aa0fdc72a4207846e08ec99588b110b61a140a9823b265622c442d86851156081c3bb823f2b4e571440b83f908aa35f46f091510ea60c5a11fc3f904764cac45b882f277e22c442d8685189908ee0018571179d08de6e287870e8e3cfc6dc4227925a1cd443989af2585076e00196c2835f000c78b8cb0833b000c71841938006367439f8e028303000c3a386d081c703244f3800709c211cc07182e7090658ec4b887311afe037c12185630192038caec800709c217143c240e38192279c976800709c2038c2e281db036e57843a3856d098a1b7c26f95d1030249d4a26896b00d235bc8f988bf0ca506064b880c882e71cf46dc41238246330c39e8c8e82471cec39f8c9281c7000c07187471c9a47ca078c0030e15038e00180e30192279c00384e10b8e03c44b887471c9a5904746827529ae048c0fc82a119a1048e001812281e3015c06440e38192279c00384e108e603c4071817b00ae05cc08289ed26c2229c0f495e72a2905ce07880072b9e1382078c00301921d1c726800709c2171c078413380063342097c1b703ea01bc11285e3115d03c63c295a501e1048e4cd8cd081e3000c02786df23f5038e5008473044a08843e488a681b306040bd87b081930064032c617000e138431285c50f0e192200cc0030e8e39341574007800e4dd400180c92c8e229406496470032001c03280e30bd9006600180c92c8e11c400382e7025e0064452806586ee01940d740c9833a15a4003819d01b211b4ad7817b0302562cb1d80c90c2e03c478a82792b0a1c1c4eb8c950ada120c36f80b30572104412740f1800e067406c95af02f60604064859712e24cfc3af81f703e603c432e828881e31d1c9eb8123259d03660ce85690192036438389d706e10366064819d000e36842cb850501b203c46e241238ea62a1206cc627090e185c106847305ce076c4ef8451002a0a3c0998587160a249a064c0c9000e0674ad7816311be036409184610e7a27946f08c4d06ca0f9c1c28ec482470e4462f40d9ab5e058c236963b119e10443a380d90e7a27947298cc506c634b206cce6919ae39540c98d3e8193001c091937501b203240b98753184a045c6f041738b2e03243af81230f0e1cf40b9412381b2165c064875f033a001c1fc8787024637b43a99287121e317a091c4550c46089a06cc0c90392165c3af8122819303243c396d8819339a411d80d9000e06740ed823706b2032211dce090e7e1e1cb6b42378266242a0cec19d0b2e06d60018634833b25c400d41938e7e20520b9c74725cd054e0018e4e826b000c69c401b80061e3cb7a4007800e006cb238d490036591c00381351522237cb23897102a503c66dc80f11b29054e60d8ee50fca218c19b8db8826b006c0038135068a591c6d041358036591c0038a908037000c003801b063e070453e401b8036007e00181348037000c7278003000e06740da801f2c52105ca8481830b2e1d7c08681530326006c7c589f103f6172c0b980ad2b32447411b41938006105c0c185970ebe043499d843d0cea56640c98c1f046f20d45f14193800604240c98de882a7000c0a9401f8006007c6d941b580ca06d20cec9710006001c0ce88a5002108ce0018dbe836b000c0da41c1800622920dac19d114a06be0018ab6834b000c701419d8006) (ReplayFast.packedGroup 6 0x9211cc23901d2204c09282531d4215bc0a682f7013e521a11cce830bc203a440996fd024a08e2174c31f05d20cc61a38114863f0d1c1e842e98c26116c3c084c905d222dc0b1882f068e24641ac85d909520c3e205869a85d313240b58347063d0b168c6907b03aa4592160c52319950af62d1972c856b458483b81d52311036e20e8202818b0ba406d80c50a5a2362157c3ff2df10aa622c8f7e84e7160c0c740e581ca0d641a784da84b3096426d83470bdd09be2bb83470bbd09ae3c284fc84b30cf41a983be84930d0c19e84a683930724706423f88b239d2108cd2b1a2e29bc4c88d2284131bec8fe41e1881608220a3c61d0021047e107845c81ff0a7417c82590fd24c0c42b81af0692562c1bd40f3859e244a073ced701962ef203ac1e100ea1bd415e40759aea390a039cb6d0de62eea019cb711d022ee2000c483042201d403980e70cba0004376844b0422083c0048fbf047e00cc2b080450092337c2ae961b0ad2540c0798e791e4a145a073c07300ea084421c820f032e047c07f80332c0e0114073950301e6014a039c073023e051c01940f39dfe39e40ea8f2880e708440398adf01e65e12039c0010dda08441098073004a00cc11f8cdf0ad209ca039c44b041a120c03980692e5e0cb473c816900021bb42fd85e914d61544281876314b6292c3798a5c811b5a341248009011901d6137826b083601d4139c6df009e3d82137c26b0836104403a86df095a09bcabd87f519a909be135841b00ea1b7c256844b09060cb4719826b083601d421c86df08220844109848300e64da4012803309360124323894484d7120c21c849480eb10e42418495024e106c20b80010dda084410988e5089610e4106823f004a01cc03a824904d60c2ca0c81692d02292a135c41b082e084410988e504de1f042e496b084935a34b3e87631d260aa473f423f80021bb400480330ace337a10dc449000a0e920edd59f0ef906fe46f87852bb506be1a4833b097d06b62ef85d907ca0c7a0d2c03f007a5eca0d1c10b0a6106061fb81a482f703840b083f9046505860e08010821b0da4003818308e21384a79872703723e3c1ed81fb0b8e5ed2085c40501c1039624f84a706a610aa06cc46f08a22fc447780e50c6501f61e8834707750176086805d0436093c06c807d0ade042c7608e97049a57fa085c56f08de086c2c680d900ba043403e856b02f60b9c09383970f16053428280c71196042c0c081610712123c255836a83032634099416199da05842af417b821a10ba0b0c24d2a65042e2bf83bb0b2a0e4c2a681a308550366086809d8152029c049c78f01250176129862b00ba1454492823e80bb04343c781db00fa0274101810d0f1e017406c409d84a601f4121809d01ca06e4086856b02161e3c3018180821b51cc03ec10d00fa0584053841b049e28040748473079208820b0c07d021a058426b8785002e093a0b0c0f1085d04561e186f107b104362c6807d129a106420684170f1e0454086816109f20e020b0c10d00fa106420b894d081a163408a878f04a602a428a81ed0dbe5ca415a858504d619bc217410d882e103420c807d04a64da4086851503da3c0c9c59729024e1aec2f5410d929a163408a84f90f1e04343af92dd05824362090c56f009d04562588455094a128c214849e80fb15ac129807d036e06e40f681f1048606b4124856f029a0d8c0938115270e09845fe86df1ade22fc1f4411583da06b40db81e9037d042e23786c704d2565cb9940d98b8e024e36f804f23f901f6049862b0ad601f40fe810b09be154c2ae836301b2186c28284d28217024c03e81fd02f615bc315856b0b7216f42c193a50216045418681471dd104564dd811509ee35bc0d741159cda0b72085c62b0b72160c2de83cd022a09240859402822b16f41e6862b0b72178c74185f70bea17cc0fe81212dfe0ccc2378419265a0454af7407d82f615bc049825303ee05841b181bf024201f40a680e90ad615bc15782c50e8e09cc3a395350c690b1620c840d25de0b9c5fe42af93761bec29c830f04e7002420c82730c320aba0dfc249004a0c34443805082c315bc315856b001a005449285832c7a06fc1b8874702c210f431989bb0df6008c0a3861b138a155431a83310e1905ee049862b0ad60014162801502f60c1c182814d0aae1e5c26981f70ddd0b160498363058a07f48458f85009606442f18e8286c7137c2ae857c858b3b542b5856f0126094c162817b004a14e413482610c690b162b7812100fa05341629525061f013c31a84170f1e47f20bdc56b0ade4e1c049825302f60924012814d0d8e012c13081270aba07f4a9a874706c505ee00787190c5615ac2c1830f03ee05ec30d8f850aa617f2187c583124a0034007856b0ade4e1c38c80930c5658f40b081fd086a10f41b9830f1daa051c07496ef0c362714aa7855526f20d8c20d878f0abe06721b1c619009e4a6495790c709d20d8a153d0c7054e497a1b8c5832c7a058421a830a812702a405382530a2a024ca4b81bf0b0618ac0fc85bb2c7a0dcc7c284dd0eb908fe4f9856b0c36094c28a8583013a090c1b881f51f0a154c269843b089a08fc38c43718296160c04e80932c7a058421a823f061d0d8e1b1837106860fa231ac04f0c321e1496d4633886a50b2318ce8d2905000e0018c048c5f))))) (q (q (q (ReplayFast.packedGroup 6 0x5948b5917322da03fc5354145831a051210cc56d0ad2195426185e30c2e19142db86b1031211a4235818d01d6245c8b440eb81fa0634029821921de03ac10e418980a606240cf4219843245ca11ccee11465086611c9176833f2abc0cf8def068a35920cfc21926ae37d4b1a8b9a82bb020c0cf915f09d645da0accb012559030e06d957702b21134107943b0aae08bc061811d8f0e47da061c20f01b60564226943b0aae55dc1178da50ad215c4095815d26ea030c2b681c3038a111400e811d048209a44b68041028a10541d2426984d226943a3972526fe0b7a134c269031a1054adf426980a6073c20a81448483014c12093a304d210540c682f484d3073c0c680d12b7d047606d8569041e0564226943b0aae55dc11780c30ada04741c3824185ae125208ec0db0ad2083c0ac844d2aee50ec2ab822f1b4a030c2b6811d0086135210ec19f27ae45ea08ed37503860714226801d00a635bc9c3804d039e087416e40c381b615b42b89577037a07140ac844d003a15a410780b70dbe047421184211cd64dd44b984970aae08bc061826904820e546b742418dbe0902061c6df0186195c2618d6f117e32da08ec0db0ae204749ba849519b5047606d9577038606f40ac844d0ad20b9c4f681c5130e036c2b686df0ae2007405b8053041e50ec2ab822f039e01340258d6f023a32da10ccdf3068a35a20d6c34906ba356a0acc50501b615a42b68159035a036ca1d8da50c5a4e9c444966926ea083c00e8557045e08642fe8731072e4bcc13480b717fa1b7c6b792f304833c5c65b41ad81b605640d682198c8a126a0d6c0db0ad250ec31693a702b206f49ba820f08a2125438381ad1c86155c10c85fd0b025bb414641ad81b615a40ac84950e0e06b410cc0db111229aca1d862d274e084432391ee8423036c316820f078906b606d8889287618b49d3812b02ba3b8438380fd0ada59a49ba820f08a2007402981ad21ea43cc38d85570bfa1cc4108838b0f6906b65ba833b06aa2df20aec61713123c620acc0db287618b49d3820f0aae08bc10c820f01b618b49d3943b0aae08bc0d68da50ada5194444966926ea114400e856900a6057414c8241016e1b7c0e781590dc1090613282412ae20eaa120d48905b108e62739170835b083c0d6845084331e1c10c422f8c86169210ec0db0c5a083c9bf939f059619542618d6f0aae190c2d041ad8f0e036ca1d8da50c5a51949d3966926ea15a400e820f0b2e06b446e82190622107c14d8265071a0e3c90291eb236645a490386a304821a0c28587230fd221e49dc86e309b2480c03389bb26fe471210cd4b50c9106b606d862d274e2224b3493750ad2083c0ae872f0eba26ec5918154831306245628e43035a06ce5be8345174506b606683b90ef643ba0c4c18906ba0d245bc8d5b132235620c4c18914ea28bc11f8a7a83130d1c555411d8536278a075cee10591036e07580db037e046a06dd669017a047407580db003a4dd40d6818906920eca0d6d6a90a4e0f942eb41898bda06b42cd411d81b611e400e8549017a4f6c0c440ef82da0622075c01100fa1774008807d01de04740758e42823b06cc008888501c2049445d80db003a047410c85270a760f8c1b295f50b4d086673785d707ca11920d9c011110a038409288bb0c09047623c85d10a920fac23b8335031103be008812501b600742978053117601f46e1839307ca0eca06dc16100fa00742948161110a042c0b081251176221407086050b2601f41dd8335076500765d7801d0b8a006400e85c52e02058200ec21d036609ec06d82e90142080c1f082392cc61fac0b180ef2b8a598423a801d0ad20864b80862d0aba16f416386b11ade08bc5d98aaf023a3ad43068e1a85d3598c0d9862d05d108e613d80db2cc210f4b3181b303fa58f411c427b8ada087206dc21d2cc65714b808fdf03662ebc3168797092e036c42e827a81b71fac01f80da84f72ebcb319661087e10cc0d981fd1dda0c2466d422f9baa0d7454a40ef9fbe06cc10e95c52cc604c4678812b2cc210f400e856904325c045d782ed03fa58f405f849711ca028407782f7237608bc74e8ca504f6356a17bcca1153e355c390827b220108be1178d5885db06cc10e95c52cc600742b482192e022ebc31687eb05da15b410183e105ee125c02280ef063e2e0c5438d971b32366c06684b5221103be6e480ef171e2a4c0669108863f0d942b685690aba16f416386b11ade37c46f78a9f1736033422f42f7acc606cc316879685db598c0d9862d007e0ba63cb84968473028424b421d975e006410e81b32cc61fac0fe421dacc62494b808fdf092e02845d78206843306cc26896630256125c17696690c620fd2103c6010bb617e419f83ec84034e9426280430401047622c82190fae20a41e0835d067101f603e888526ea096203ed375017a22142b5823900fa0474070820705d2014a08ec07d0ad602f411c8bb7110a4dd402e805305d2158c2a1849912ee11840b588b50f4a08744448ea1018e04941298433087e0bdc0a683090556027cb3d407d80fa094c09288891d4210fc0de81c305ee52942be407d910a02f49ba856b0472038408e80c700fa0cc41e7411d910a15ac9ba8ea1023a061412f842e830b11bc1868375061104762378157023a00240c288fe823b0474062814d00d6) (ReplayFast.packedGroup 6 0x51403b8bb32b922c720a2c145101205143a38963240d05160a281590f09051603b8bb31c6a1a640a28e332c6a15c4557414581be0d2a03bc22f1c6606740a2807703f62abcaf48707031d051671a814500ee56bc0fd8aaf1c5257a439d87071a3647fc1ce8a152c71063e3a3896323fd01de0a281fb0412388c71a84832b5e1414106860f00ee58543be873b2b96283c6894077ab16031cad7804508da141430b88b3109a264c1ad851f00ee32dc31284d31d3658ec0c74209869235b20a2c787028907ee71a86f11c4505160798df70c2e07ec2198225087e573424180b90412480c0a2830b2a8608d638f91fc841326ec0b892050e3a08220fdd37101e637da0a2c1450de21bcc68840f383f603cc557422f8ad2067210ec9c31c69078e20583a683ab15a402941b1891a1e3a040d2d1258a1d9c969407781022c7c7158077176606c46fb8405055230f471a82352c1632dc6d481d5045e2aba0eac61306a2346c12f846f03aa058c1878dd703c6251c0a7951f0e6a1bb40638ec883ab13241a286ed1d7e35b20d8c077176638ac0408b1f03aa36a40b583ff036230f40cd8ecb1c6906c60408b1f03aa36a41ff8077176605ac0ce97a3036238d20ead2f103a907ee2b8819c8103020403b8bb303aa38d40fd8aaf2f12346c34c856b1c4507ee0ce8e351c6658d40acc5691c45020671a8df7033a01dc5d981d52b8a30f423d9341046a08746d48cb707c20e9c0fd8e3280ef07540ac8df712e2067430b94d5037e0ec4073893d155e38ac58f8c3d0336058c65b80b7080e0204b7c906508fe503403c807720ea09b483741599c5608d465b8e35033a185c11c8b1f2626104c0ac8da88473067447a8c3d139236a44ac8e28846b38d40ce84030536123410e8c3d03aa571411a893b0c2e27242398da904f210949a48d1a846b06742018e35043a30f40ea95c5163e270c5d9422fadfa075210ec47b2e3e38a210cca311dc22e1a108c6e51511083e15a805281df03bc293854902ea169a077c62f01de11e20fdc3531a35078e23b8dd683ab209471587531bad04c62a5960b0bfd037e06f805d2f1206d2097c46b2cfe53ac3438130822b04542ef40df80ba279c23580e3000e060cb14931312e2105c27080df0bca2494121802513e207ec09780690e4e0db49a18332836b08dc2df8011038208cc4d0815283630654765412988d204a2075c61728660894a0e8069047903660758dc2801f003c06c41a78aee12642b1869909b5067e02f93030095036e06d81b483134d6c1cf415d833216fa0acc3f9127104ee1ff8dc2821b103408641319d0e12ca095c2e32bfe0b62092c73f1785044e32c896881d71cf407540ff8d960ff43b740e78ae2039a075c73f1ca1039e97880f081af1d1c18b40b18c2a149406b4061890e57aa028c2f101ce069a025c6a72959009e06d80510096511424280270f0e5732013c0db0ad20144058804b288a15c4a61856d00121224242801d00a608ac2cb85ab0c8e03ac46e8027010644d4840941d027a43e2013c027161a2b1489a920523d6474c35180610622107c26c829b06ee0994420884323664e143de8255067a044a075c4850c8e122c075803f008a04ec07f40eb891612144a7819e809702c40288489090a122c221843301b615a411a856d009603ac06d8125003a18b410785570c8617f42cf812b0c8e190c004805311ba04c4586918f23d6474c8b481d50942107c211908110820a6c132941d00864e148d990f92b0e478a098c22500a604c45d38e09132237fa098c35d1c862f4c4c88e5281d7012c06d80510ada08d409280b100121224245801d0ad2014c67882b5016e0a6c63f8053056a010c2de832309a9012e06d80510ada08d40588009091212142458569007e013402580eb0b7a33c409883231add04c62de801d00a60c8c9e091cb05ba108a075c0db00a210cc0588045009600fc2b68125090a122c21f801d0ad203ac095c0ff1bee03ce1ae8e3281d7191c075830914fd03ae1ef80528163014421e80f3016203aa079c0db0c5a159429589748163014422180db0c5a125c05886170aae24d2058c62d00a208d424b85830b82122406d8f850262122c2b68569274a007409280b1090a03ca07fcac526ae2a7a079c6471d1a15a49a6855f033d01460288da500a218b42f8856481d704ac6bc84968187078c0d88b8280a3083c06d80c3087618b49d3943b0aae08bc2b68889003a15a402880eb01e61e1c36940f381b615b444493750ad2067a075c1bf08d211ac0c689170e0e03f407590dd04720a02075c0fd14d628cc8704051acd200249ba80f326fe083c06d80c3087618b49d3943b0aae08bc2b68889003a15a40298159037e11a4235818d00a24e1c9d180431e2e057416e82ad20b1014607e8707031a014c3a380eb0dbe1b5c3468e8d00a20b5c07f415980124dd410780db018610ec31693a72876155c11781950ada222400e856902b225b4a0e8043286606220acc20f01b6030c21d862d274e50ec2ab822f0ada15a43c384472746056484040f3841e036c061843b0c5a4e9ca1d8557045e06542b6888926ea0074b9282190bfa08442d880f2828b388437a8d1881e715a432a84c326ea014c4dd8787037e11a42358493031a03f40e78041028a03ac07980ff81fe059417d89d702d62dd207fc0fd21be)) (q (ReplayFast.packedGroup 6 0x106c09c8117020e00ac241891b0369041e09c81610236037c08341178236037c0d74085810a172409c8161046602142e481390b8e001c08b84e102560d741c2412b8302126208bc139010a171c00385c901be04e41c284e106aa12f45ba816107ee152a042c1170272058403180df010a041e4b88619017a041c7688236820f152c25e96a916e9021608b8085027205843a38619051e4742042c1170272058403181f90836041c0428132822f018c08b86470171045e2e2806303f2105c20d84110192231c46e8523010a1d1c185907e819304e42704007800e1382044c2f70191018e0448063025a106408b813d06ce097c760824d025504b603180890236092c09c85c509c204b4198813d88260a1cb3982b90d621abc4aa412d827a0d74096413d9b8606cc1fb81378f9a3812096c349035a350c1fb833e822f046c2e28330820f186416e40c9a0e641e413c90748113018c09c8089019217140838117026e41fc0969071027a336c3b4876d11ba41e412694d6827b39ec83f8e7906224c6c656835118ea1cec636412d8b8a04b209bc10701921714096810701920224323813f0282092c09c913521f215a4abc411780c603242e28107010a045c838812d881a0c4208fc26920f1045e15f82a5056241e483786dd20d9041e064824b0b8a0224031801d0182041c042907e820f3254060813909c2041c6628915167a045c5b04107994a24545ac40c9827205ec0b080c90112018c083907f23a202140fb8457095e5b3422a410783260d5c22b873f095d022609c808902c21d1a044c31f0e8e0cec2e29725011207c40f5821b078e0c42044c5c506220f1c33687790eb5018e09c81f503de07e403180890b8a092c083821b023e5c9409683cb016604dc2b48ece826f05a419d931b062104b609c8cdb06225244336411f82720eac1d48eed2f6a047c219846f12b9047eafc8310820f022403187470182191c90340c182460d5c4ca40bba3be47a413c91fa80c7018c044c13902f605840fc87470421018e050809903f207bc0fa81390b8a092c270811f0c86191c31f812d0ad2352c0838063027a44d2031c29b0112533428382d52372457c8c391c921da469c031815101f202ec15b4089a1f203e4b5a80c123d633b4b968da70111041e6a5813904f204dc09e810721e2462c7b180f92d6a1664060880b11b9041e09e829b0272533416a810721c6460c8c080fd05e25eda083c26d0b3223747368107239e46d42a291a2820f04f48d9810722ca15148ad410782a204e415b81d90176041c3f496a32606215c873413784f20a6c88b9115224a44b4a6682d522464484a77930503b104b604c811f0c7e190c09c85c509c2092c05081ef0ad204e46a5950f1eae449c8c2813d21d603e4b5a80c10bfa0af43968836823f171404c81f9003a047c09688f90661047e09c96e9023e04dc29585050c4e190c32385fd0b0e1cb439486590cc21b5c3504341a96e0b7a19cccdb1f863bb49cb41c98832052a00fc75f09e223741a281c8803b04e400e84e10672007cae2859706610cfe5d1834916f10cee09c892b00bd0ce69ba83391d72362c1aa8ce886734dd45018e88840f13c446e83410a45007e9ba833901be04e41038105003e1384b3481b486734dd409a833b00550cce06c835d13290cc609c84e10ebe23740e4835d06571d4c6f5431f863e0d5c1ad834d1a150c7e18f835506ba319a18fc3ef19510c4609c84e10ebe23740e483570a450c2e3a981731bd90bde17b91d904f6479a17bc281052e475217ac35b17b90bb6b5a819085d315ac00842df99da0f6a163c617058d0b763a3907e858f001cae984e0853314042de414b829602a60fc86df058e02a414c91ec815302a404f841703e656bc20883e10246335c5b18c95193e184caf8817519890b1e04f84170dbe1d1c06c8cd504d247ea161c26515890ad645395d2855b2d0c0668c28853b0a748f6409f855a04e40fc814b0dbe02a42b4950f013e0bcc8f6829d0aba42ea156c0a9029607e436f8571158a09948f6429da3ca09e48eb414b8ada02a204fc0a900ca07cc0a5943280bf0a7404f8a5100be29d204fc09f069231ea14ecca9013e2b12054c0a9038310442068018815307e409981c1002202a415680df082e542c3a3861904d24b044df922f053a496a156c1c1002202a404941c183820aa609980df069a04d20e0c1c1083901de279807685331b3403b429789da01da042c08500ed0a3625b8076850313ac03b427b89d201da13cc4e700ed09b6267807684d31b3c03b42658d9201da028ced700a10956061832a82ff143c9d1410d82fe0432046c29b0119017e1a082c28097017c025424b82720192064c1390191086e21d821a848311841c1423d8c2e50cc01f925c84771a2c37b423982d6066411c85d52f4108e61ff824a845f370c3dd8d0a844b08ec8c4421d85ce11ac24184508107020c03b42198e0e04e403a90f31dc20142108c61923a101460288d26841f084410c409f86ae0d6c1a08d5e804b027c04a8024839f08140e7805282bf056c0af820983fa083a0fdc2d50dbd02d603b80b523c5030e0e980c282e71cec0b9419d852e2af20c7cea902d652f20acc1cd276505166b7807681e712d403bc0f31bee051458f80771766056471a8a691c5105660ac8077043a2eca0acc7df116e) (q (ReplayFast.packedGroup 6 0xb3434686870daa0a6c01b827b005e043c02c920f24a61ae43f887af00c6495492b8647007215840e995832279018e38d83850c8e495a02cc10f0daa00dc13d868d0d0e0a6c07b80590c8e4adc21887f7270a045a02cc03700b2043c01786d50536059c3d5803903a6106c031808682cf0e1408780370daa09ec34686870d120a6c9c281672566488c01c850b03ee45d20b3c6b90e36489207bc10f006e00bc36a827b0d1a0a6c2b080f70fee1ff49c287af02ce191c0d786b9033e44da0d7c10f006e00bc36a827b0d0e0a6c8a4819f8072074cac14167806e1b5413d868d0d0e0a6c08bd22b0d724ad207bc5610daa00dc13d829b01ee045c95e914d04fa0ec474641178d5622848a640f7821e00dc36a827b0d1a1a1c32c829b0c8e054408b80f70d56228488d81f1007105461419342822f48a4900914b05f21ae418d813f0fda201c0d8835e821f1b5401b827b059a0b5c34686870cb20a6c0d7925124421ae43f4930308624a9c2b0914704fa082c1d886ab26864aaa01bc2cd05ae1a343438659053600dc843909921620a7c35c40398daa174a01bc037059a0b5c36a810f0072426c0fb85d305ae0b3432390a0821f00dc16b868d0daa1fa4087908903ee0a342e9410f85ae1a1c36a8673053600ec08786b904b654ac17890bd06ee40fc0fb85d3008a15c42b4853e80730a6c36a82d70d164c0ca2e83b10d5a082c03394472772045c05785970b9e059c8264037859a0b5c34686870d121b5414d8151007200dc13b90b5213e432c33f854527ca1fa48299303288e15848674151a0be417482d906100ce00ec33f85450fd2410498194470ac2418a01bc2cd05ae1a3434586d505361624154819f03a6104c15881172136420c0f8803702a2419a158c419083620cc1cd807d01a9045e356806726064ee4a2e9447041602bc2cb8761022e158485f90d103e20ef48354117a09a41540f883bd022d0aa616682d70d1a1a1c32c829b210e4264858850b053f1fa49818891051e42cc2b0904b04fa082c1d886ab268642da147c71b0dc60c743538710833f162401c82cd05ae1a34339829b033e1304419883d26061e84285908300ce1ab41059447208e1584847419f8daa14bc03e857b033e0b5c3469089051b191c849419f8a5e1b5403e857b059a0b5c34686870536142c3f4930327720a340d7909b05f2019ca238167033d0a3616682d70daa191c2e78597214202be03380ae833f413484d90892f6e42ba08dd54f0b9d035619993d680fb15c436a811b082a102c3438377051e0a3416682d707c21a34345867305361e3c03e9237040e499412d855d0ab61fa48aa819f25bd01f603e852f0a6a14dc3788607197a03a406a82368237046c2b8829e854b1914470429f8aba0b342ad832f11a600aa08dc28f0a5e0a7c37885710235035670c80d52a3d046e03e86070a7a0e4465e80e900ba08dc02982390b96103c08d8e18853f0b5c34586870daa15c4103878f0836174c0d7c1af21790a3e36a80f31ca509de913827b212109b6323829c84ab0514a3d821a843f0f7416f421d8b8a0bba092c1251715086e95f92a5050242f210cd08123c6084613d91ea840f433495a827b253907ae9478297257d06d685e928f035f09ec952415782ae193a0d6c255031a26548b741938ebe237478b82c080e70cac72f403380662dd437a807282d709948fe4161978605ac049cdb702da2e2a027c04f0c8619dc027c16101261e1443f804f01eb068c80b404f809e1e1443f80f500ba05a2027c5e70f0a21fc04983850dbe013c93f81a3085e0f1c07240938812102c049416984b20e120aec15d06a60e120aec1350237046c30f8153adfa058208dc2370c16054c08d801100ba02f43098107043e08ca0a9c237017a058402e860b03c6041c0998401066a054a097c07d025e05a40ae97828303031c0b1825f030905a61c881990b950506b0c80e908a504be2eb81990b1d03be0778619031a1d1c8b3412b8e8e03bc0c6917a822f446c88c827b2085041e02985690a610416219947e81932e7c0798b9c806300c417a8c3080e34434884827922150006083808500e2000420d80c9020a04bc46e4105820a15b4191410588361d7c58c94031d1a04e49c182e111da02b4a41829d113a1af40ff875d0ad2199c3978701020a591c75380fd0431041620d813904ee0414176951481930324ab888dc819301c400080850e9e045c064841b0259045e09c84e109e20d2419540c988362c643a3972501a24dfc056863d07460b62038c001010a04ac46e80c900e204b4ae1812e80e3021400e8139082e052c3a3811720fe371c0a0807121ed03260958001040e0322095c0851d1a4ec49b6812b0dc2105c2488117240d04ae042933b025504be99891f2825b23748e5876b23d90006083848300024cfc096933b010a04e4097819321dd04be3a3812f06aa03648f9412fa67e3b842b4829e800304b408384832676021420d814b02d211ac173812f030218943988747000207f41e988bf024647ca000c46b05ce120c398841b03d25bfc2dd94a72afa0ca4000821c82d3106c0a5812d09064cec3a38169020e04e483f814121ee064e2b480fc830304e4270875f11ba0cac1ad852282d3106c99d8116825b120c99d808508da1d1cb1d812ba3e6045e091835b01b1041e08d82a90236) (ReplayFast.packedGroup 6 0x642e2856900360a1c132807b013b09945628e4301e604da03dc5690f5225c49788ac501b2390c07e87471dc24442027c0190b8a15a400d81b9009e1034b2381c72016080c01f963705e6052426f806d1d7a25ac3fd869728360aac66d404f803217142b4801b0372013c1018f8f2f3258dc30b806500f611b4b8b404f8032006c20885c50e8e1e1c06092d0803715c400cc01901ee006c04e817b202d006600c801b8f0a5bea00cc01b00ba013c00c87c302d1013e00c810f0b3e1e24282804f021a3dcc0ae8111034d043e0dc81c10405042e36f8413005a03fe07283190dad03de209814a81cb1b7c071c02d2699030606093d681a72b1455a86f1042a038c53980fd0e0e034c19e8abb1506588c54892f1082e3a6c54e910707e2297a071cac5156a25dc45887a31576038c548962500962a0c1a18a5e81c71cec008821502ea279455e85c512c22a743d480e314be1d3c07f40e3890210440dc81ab1f1e080c01f9398812f15842ae8026812300b436f408b88fa3b8a043c1992de101f6304860b0b1501eeb2380e280ef5074114406382a601dca6e966900c501de0df96fd0035019e2c4807680c718642e6812a80b71cec22b405981e654a202aca6b0e0e4802025c469082a4bcc12f97610a7256f201dc25700bd00be0728384805b016c01780b9005900e6045929e805b016436a850500b61a3434586870d120a6c016929d25c248dc01d953b0fd21fc498187af007245542ae8561040e4ad496f82cf2a32499201cc29b0072081c95a82cf24ca1ab410540399eca0a6c2ad855325be012c93282cf19da4334ac1810b259100b6043805b00b21a1c34486d50d161a34017802d0072084484040398072021c02d805900f615c434386890daa1a2c346802f005a0a6c16791c523661ae42a287e925764c0c13e83b5233225b40314039810e016c02c807b0ad21b5434486870d161a34017802d053601f47218537012e1fa4981889100ce158401c82cf0ef6440c147911280731b5402d86890d0e1a2c346802f00b200b403d8569010e01f472185370536025c3f4930300ce024417c8561112200e4045837d00aa47aa048d22b21fe09ec0484097822e1ae413d913921fe02463bd909280fb016c346808705361c6c03e87f7270a1ae489c8561247101f6043805b00b201ec2b486d50d121a1c345868d005e00b438d80670ac2022c91c877b197a01f4889406780b61a3436a829b229a44e413d86b920ae1fa416793b92282019c04880f722b1021e02d805900f61a2c4e7407b828e068c2b5805d0c0d015601786870d121b8c38d86a5070a370c11787110ae20934758402d853615742ad8087059e33b403d85530ab6141404b871b25c648e48699157206604fc02a92cd005a042e559810a812f154c1c285690ae2485c5628ab31755021e14d832f012e043c043921524d2499c1be82f90e3633943dd8dc2810f05440b386a70096021c13f889d076e45620b3d2e322ae1da413e92e5076a22748cf41518fee1fe49c288930d720a3c91c410fa49e451494f828f1132012a07bc6550cb25174a2b80ae81174adc13d90d2810f1a9c0259527223d016636a850500b600bc346868b0d0e49ac9408fcb243a0a6c35c87e91122016416790a704f649bc93c855b0aa633b49418ab30e360e1202cd243051e4a0c2ad856100b1018e1d580d480b71e143c386890d0e016c017864700c611b4b03808a80c7191c3c3868700b63d94282802f0d1a1a2403180870115018e323878700b600bc343868900c6120404540638f0e00bc24a85710ad2191c3c386890d0e016c017868d086a11ac031408b9d1a0592031c0fd221e083c0b281131d1a018c0c6823080c708740dc82cf07a9016e28d87850ad200bc34686870d12016c031868d0d121eda043cf5912bd01f629b82fd1a4d018e3c386fd13ad016ebb092f30f0d01669379243243a15148a1402d805a0d84a9d4039a1ae4a8413d92ba806f09ec956402f8d0e0b5c02d8039005e04fc83d402f8072016c01782cd0d0e156c01b83210636498a01bc02f0aba0b342ad832f006e1b5402c807d01e629ea02cc0590ad215c453c4059802215ac1ec403980b600dc01782cd05ae1a3414d8063007241b483786b9260a021a01cc0630d1a00e428d91b28073016c09f8055006e018c14d86b900b21fa40e9930300b600bc166829b010e47143238038810f195432c820b04fa1aac1d887f311b9018e02d802f059a1a34031813f235246ec17c808b0ab647c2031c02f00b600dc16682d70d1a0a6c836906f0d721fa4981804b0ab641f202dc02f010e018c02d855d059a1a34890912305f2022c9cd40878aba1a1c8974063806e00bc2ae82cd05ae1a34343829b2092411c82786b90fd222442ad828f20a1016e017855d05ae0a2404280390c8e44d201bc02f0aba1a2c01b8e25006e00bc166868d0d161a1c8ed91a5236e0be4045855b23b9016601683610cfd00de16b868b20e500be01b868b005e27343c28037805e0b5c34590ad25161a1c345802f253a00bc346868b243e1964343868b0d1a00bc01b829b005a19fc3f49303086206848a28561253d00de16682d70536492484b920d005a19fc3f487f127721ebc92782cd248a0b5c84b924700b60a6c32383850e36492c0a88561249a44ec354958309b2074c2cb88c2805f)))) (q (q (ReplayFast.packedGroup 6 0x44059413787421d1a09ac137004a04d40a591c8826f144c0558025026a010c951850d260e1db49544135808601bc27d80b2826716f4358828a8263030404580e5144d04be23b897e8257022c0728d24824f26eca7480ad011504862da822682330a8c2624003854a000a08bc26d000501960328002822b08f400140b18162000a075c0eb00050446ae98002821f0974001410d85ca000a081c24b000503d64e9800281e3273c00140ef8ef6000a074c6d30005039ead7800281c32acc00140dfab16000a06ed5cd0005036ea198002818b508400140c18c4a000a05ec63f000502ae2e28002814f170c001409d8c4e000a04ac5c90005023e314800280fb15cc00140638c92000a030c64500050176321800280af190400140558c2e000a027c615000500be2b480028057067402a40258ae2000a011d5ed0005006e61486f11861005e2ad88c8802315b4001400f8a3a0512002c9cd000700bc07880030046006c0e980f480070274015800f002e11bc001862100220094074800504be102c80981851a821bb40c38745012a098c9b9856f0036074c00185d304a90096011878f00460e1411b809d001e005c001823504de10bc1e781810991008e012826b25e251cc248802300360e1431080630021008ea398621002209ac21f801708de03a41108399004500960128005801e001409940258056005c23780030c42004412f89b3082a40a4012402b802e18841298010801f005c23786210022003c06e81190189003e02780170c420044173807d090e018480d800e802f0e1400b81350de602f200bc02b000618840088785013a1c1c01792d5002e072c090404f890609aa017c02f01c100ae09a8385067a00aa017c48d0181006e298862100220174310801b00060e14008802f04b2099c03e401b80361884008961900a6013c0c182ff1011013e310801b0022586402980df0e8e1864027401b820e006cbc6801b01be04d4119801b0c4200440738385011e0d3c02b84a2811f08dc00d8003070a1884008836507ce023c30986f30e7a090412880ab014e106c17140ab870a0d3c099408f803608dc0478003070a1884008834f093a0444b27408f8036188400880e701be000c047849d04e2542c45f408f80ae006e03e838501c20d4c09a801b0c45018e097918e8007000c35a806301171b7c01686d680c718842b780108007000c9e880030c42004405580a705ae00b436b86af0f0a022c031802b024e02e40d1408b8f0a02e403e406380061884008802d05ae02ac36b80e5048d016e24092f529f1006e05e82370c4200440f185330036093a002c02b06860e12001c6c50c4200440868005011e000c015806308da016c169814101b618840089619070a022c307833d09c9022e20a83e10c420044b0c86070c32076a02dc621002258641f086c5070a127422786f10c1e016c0ed406380060434002808f021e037c11b80630c420044088846701de129436f84bb2c1612bc97884a3022a22ac45a92f90f4a022c395810311d504561c2862100223b4c2ba844e81df000c002808f021e037c20a80ee821f08dc087802a822312740318391081e105420d85cb0a7a08e4290410f870a036c124833d082a106c09840db870a142419e85de8007023c1c28259011e0e141378005011e0f8406d86ed021e08dc07080630006053a087c6870c42004423980e90222550c11040db8f1a1884008856b01b60e1490183470229036e1c28f070ac5023e002810d0c420044047810f05a6036c454960e81b70e1406d8509022e0d4c70c411780c6188406d8391021e00140088e9b01ce106c29e85cb0a4208e4795823681b704d4086808f070a1bcc3c29202811f04cc34380db011e1c0c37396430255036e06d96b100f9036e1738621121a0042002c6210022036c08782d9000a51cc08b8137060e0c14130814d00fa065c1b788f0826f5444ac086e70257270403e4117a8e6036c1d686210f16004408b802b024e01740d14127a5060c749214117a8e605a2088c62100221e6c175802281b7036c16c810f821a04ca06dd4730f1e036c34683850dae1abc901871b2409036e31080110aea51cc087862100221e3c06d8169034600bc2b7813d00f9043e086838528e61e3c1bf810f1e0e1272087d473070a01f4189802b068e0382086c78512090306311807d018200ac1a38384818318840088127121603041c2407d8c4200442b5807c81b71c1c303928080fb036c1c2837f01c2068c03e80bd08b64ca448140db8c42004402e838501c203061a98134813b1884174407d80fa018e03180da80f7188404e81d5027201fc163864700f6000204ec56d010501ee003841128d9013e383860723fd006e00d804f00f61e1c00c85c703720c5414c80ad064a51f203dc4110f0d013e3c2801b8032171c00d85792df606e4331842e803700642b68146803300642e281b9009e104c10e8f8f0142006c05c86450a0a53e44b892f1042e064404e8802803701ec0278019043a028420981b902161414060809d0c8a006c8fe40c1803206e42e28569009e104c100829c813b154c2d98c69088101ee00c85c503721e1c15a401b8032006c0dc85c50ad2013c209820123ad006e0dc804f082601ec33286b70882006410e80a10b8a3e3c2b4801b29f20194282809d0faa0fec0c8407b809e) (q (ReplayFast.packedGroup 6 0x1b7c43282930522195400494830111003e017800e80431d7c3a3807301b24b6486a82812571003e000800f0a365762007c7070002025400780750041003e000851b03f202e2003d50f0539000600c8025000e0004026800f29f211ac5398ac5005e2ad407e90ef067a223a007c04d001e00940008ac50032034c27080070ebe06740178ab5005611ac24a84851492015c96581712a2a4804b5a86f1140a00d454d40578e3a1c6c96181272401013600780d3004a000499f8019009a015c017802a80af120c00780d3092a10dc1968105267e000400c8025000e016c076811326a600bc32e804101dd013600780250002034c99f95ad0032001c017802b050e542c090402b8ebe00aa000c02f009a0064012800701fa11aca7c8000809b013400c800f004a034c05c800700ae02840518041007e1b7c001830d03fe018477080cf06b6390a030c019001e034c0008071090253e421a963080af003c06980b900ae000ca8a90ef00320094003805080af003c056805700c2000400780d325e21d1c88293ed1d0e016a030c019001e0094069800700a211aca8a94f9024e14e43af822680af000400c800f01a6044c32a80ad090206ac02d81792b1e0a52026c00f00860064069850d098e044c67c80430a1a131c34a8226801f003c026841125e225c410281570405013602680190ebd0136026801900ae004401280b30002067202bc02f001e015c0fe80112749015e02b855d2755015e007802f0032004408c400f809a0064007812d00ae018401780110aa615740a78ced01ea23849d5820302be227403c805b03a104b600880b901eb0134012841100020b0c00c88c7033a4b0a026c0f5009a104402d86b502c1048638380ef81fa0552026c0ef0242106c0178011004a04cc0a4804c8243004436f40f580220392077c4ff0279013600280011589006602680110dbe106c05581310bee178c09580e5026614140178b27003203bc12240198156013400886df083600bc73e808b2e4a039400c80252a2a00045358164809b004402680f5002e133409640f5805e1434a8740d38836052a026c173005e048420880ab01a6039c07a804d03d213d42de40d382f600945628121082e106c0b98819005e05f451580d314b905f6365874727ae48cc15990c682e705ec09080ab0822106c20b817282f70484208800082e71d1c012800f26d22b149eb8a5f0d960a9a090c12102e6013c0bd811082e702ac1028203036e04840be82130a0a0044ba48173018104860558203040a00bc3a38011274a0484007417b805e02ac1028203036e05f41098505002205ceba4800f00c21562026c04d1d1a132a0b4cbc51caa394cb1a8e3882cf077c216879e81c318440c74049804a1382011c055041a009407080490046288c11189ab2d1103ae075803f12da5e74a6141618022022a0aec9510359056e5e58bd5178a3abc5c64155861a0bec53940cf819e2952042c0850971054e2a9802f004a0034004972d09c6238432a865f242e2b7c38241519116038206dca1129150126024804d01b501de02a80e708da284403b409381260ddc0b78160829f3a3c80282971fa5053628d90808043008483d814d0436146c96a82812569038602e80bd274a01342a385412aaa238432c80e102b602ac2c3414d829a00840da851b040d05368f7802f02fd052611d81ce81c301340ad925d2ebd0086010813d20f60a5c8fc4021805e008407090151fba1a2c41f40e180423d942a981490ce203849d192be8293008409e9296827f00bc2614021804204fc8554147805e24220a2c02f113a4e94104413fa17a00a42d4813f274a0b140a0413f8052167474c8f650161008609f91ef004200a2086c09d0aa62382010c0210b5200bc9d282c4805300bc3384021828a554491682bb2aa248b4a82910f0aba00bc086914f121245e40148021258d0516017814180a602ac338413f8d8a07ac28d929c8273017405e942f0aa64f6447041378a22543a092c06d29b502660b9812480731c6c01c4005800a000c04c4135827204d409b4099836a1c6c04c4139826a4b5209bc71d25bd04d638f871b25ad04ce357808a81af000c18640c1a1864b1414b929481334a9c04c9290806f47ac01b8279050242b201bd0c904f64a6a002d295006e430a001c51b1cfa3e9c002800323da0a5c83b40038182154c02b8f5d000614e4037898b062d03067d3829c816743049618281255502a644a93b281370d1c526409984f642fa031c41b0151005e00b809b015a0284023c02f0989005e059809b015a026405580250266018c02380d7131616d40ff802f0aa60b2c00b80c102aa2b7c09a40d78156018c09b81c901ad04de05580a103fe090c10985af0182154c09a40478156106c05c8f1f03fe01840234063827216042d6806303e602b400c84dd027e04dc3a1963b2a3504fe05581f3044d018e06081390bc602ac3c38062827307cc04c80ab027205f473b4139815603042a98213026b000c8fb41338166026c056812d81560a72059c09b005a02b405586d70d664a2404d80ad005a1b5c35980e50d5e02ac09581e7059e0b5c16a829b24a249b49109173254e4aac0ec9305064d026e0598135015601ac037809b003204cc14e40b38156052c059803f03fe028c09c85b5025a04f6359808a827302ac8f240b3804a) (ReplayFast.packedGroup 6 0x9a44d98cd3015e1f6c3ec87bf0fa6023c043809b1936240464240218276016a002c05f003e00040298083042a1b7c09e813301161ad4aa589bb096641ec055808d0a56021413082d907c2105402d80050a3600e200fc46b0042022404589bb2a2a007c16986de811302242ae80ac80bf000423582150142034c066802101b6098405d805e81b7000410a80d308d60c34184800327fd00869c38020819b07ec00f40cb80a6020c28d90ef01a641da012c47b042a009470f81070012123408e40938126033205cc0150171024e02a80ca80b30b243788092807f00fc02c402d805a0162012c16900b1005e012801681b300940ac40a9804a02a203bc02500ed0356156805880f701ec02c40d3804a30e2067c35b00b100c60188058803b007402c40cd867e0162065c1b300b101460128050818b0094bce408381060162060c025291102f6012820e8177009436c40b79a96016204ec09d170902d6012896c816700940c540afa90a0162056d03d00b1002e012800a815700949c440a3ac6a0162050c025016d027e06580588137042402c409786ae016204ac0cd00b1024601280fc811f050c02c408d813a1592042c02501f1020601280fa80f30d5402c405586ba0162006c059004a015400693b280eb146c8f240739a3e0162038c0030a3647ba037c025016e036c02596dc80b300945638025158a00bc55a86f115761ceca9688b11166216c4268011004a00bc55a860f158a1bc402c403b802203ca011c023002200ea033c78701d100d69ba803480cb03cc0784023804a008a031c41f02b9017e08b80b480bb00244614037800237fa00ac015006d01560008102809b00940008064808f11f42a7404387fe0abc0cd842702cd00fe0218377007e024c3a38001031a225a021c377007e024c3a38001031a38dc7288bc307fe18441ad8cc3035206248b7840f1bbd00feb058bc50e8205bc1bb87470002285a01ac33b004a2b1401a809b00bd00f60128063158900de01289dc8047029c011402d810609940f280670ee9006618080ae801f11640264007800e003c01280370032463c0e980b7005a00f416581d3016e0a6c05a855b00de25bc8fe91c52366481434e90f8805b074c0078025006e0064016803f0db202d2016c043231d003e0128019231e003c00381d3016e0b5c02140078032001c083400f8032003c0838019004a003c05b82d7005a0b5401f86d92f3a049401b80b923a6478c8f591c5226a46ccbdb80ff27860d545864043a3a6075c8b4403d802a0b4405b40378032010c0234019807a002402a8037003247f201bc03d00ba002428286c500e200dc751811a80e30a5c078405582a2041c181918e807b00f406092c500aa430c1408145255901560a38080807b0154012812b09c200f407292d280d300040834055827a4ab201ec59923390036006803d0229008e00480eb0a36008c2828055041a553c0138133006d018e69e83511c2d018601280a909c20894030802501c602da030c03b0539016e72180e11b85015e0b781751591013e0b1810e809b119c70a403b8012173a01ac29b067600ea014ccb9082a103c0148bbb170e2e441f28bb48057025c9d54029805236bc6ed89a11c6d00a6b0593db1b550086acb830c803f11ac2294017abae522200ac1ed000d003e0f380068013146c04a800f0012074c00b8009012a0862007c00f012a02ac67683af0271003e04a800f027a00bc9d180090a360862007c0950012003c00f80210156146c02e810d002a2374014816b00e500a604a80ab001e0174004801f0042043400a855d19da009428d83db081a104c8fe868f0069008673c8f61052e3d5200fc095015600a2007c51b001202540079080801307bc0044015931600543964017805e42040bf8141001f47f414091ea800f004400384cd002e33b41ee800f001201bc99b88dd23da0994039400f81ee0f6a003c00701ca009400485bd044a1382003c007001200bc19b81168013146c003c011005e002400391f7026e02d2003c00f000e0de41504009801e141c01284e101ca042c0428224800f0094010804f0012003c270805d003e156c112802b0022001a00fc009003e008402e8001013e07fc008963727aa01bca22402180420372015c5190d62024436d40218012003c04a86df004252dc08993cb012a02d2010c009012a1b7c0fa8001013e003c0158341042e0f6c14a97b50cc21954a79874927960082015c00f0109007e0008009011e4e9ca618433087e007c0628338803f530c034800929ba000404f800f09c201740ff96370a021d7c11240098012003e0558017022213344be4009815a003c209821f001e02b40858009082607fc14e95490dc1003e00484e1015a13c43af822519da156c2ae913e801307e400080ad001e0d04004400f815a007c00780b48043000406a80ba803f00040858009803e12e2000c009000202e200cc08b0d660862007c02f026d000628d80008013000428d809508361b7c0318411082e003c00c802b282200240448021110e04d2004c02b0caa19640128019000202f402e8505012a003c20b841b0822018c004855d09c600d42a98015011a4eea015c019000202f402e8095001e105c20d841100c6002436f802b011201340a98274809b1b7c0c940358e8e297c0918dc68057000404a813e8013))) (q (ReplayFast.packedGroup 5 0x15401a800f012500260048003001a2e8c5cf8b9d174a1bc439d952d11621f4c41087a3019e2d6400a801901860c3c5c783f3002200b200ccb9f174a1cec5d18b9d0de254b4458885b0b220324053917b0a7245e200acba3173a2e7c39d86f12a5a22c442d81630b2200440644009801212242779467037600543a3853908de00641878034803300340e980b314490056277800d03a60064237802108160052010c3692b7e040200cc00d00060264903851b23e50026004800d8046019a005c05518b9002600181771049000e0088083006e074c0048019010600bc050821501a600e416a800b042a000c010830d0019002e10a80390042002c00640198012004401c8011003204f40998026803300040048011010600bc10a81d3189a05b401b800101a6005c86e805501a9005600080350061003604a809f1a4d001e04187870072001c84086df0116002c05a81c3038a0054b92896f1cb2018a005c08b0d6a039436f8007210202a406c806b002a0b5424483d712de18ca004ce17080a002c6e180091ca5002e729823f1c3e025c0ca847700e637ac0f08cd4801327fc70f4001802200040268107004a0004026822b010600e409e802f0012165c006800b19f20174030400d800e02a4840400b8a3641da004c0250072022c35a802f0dbe0a6c041800100160064004800c8033020c3758019033211f4043809b0459002e09e91eb027a01d2004c04d01ce037c837806f237500060088009004a00041158083007a00e436f8133011600bc35a800b01724202005c08303a601c4019804b007e12cc02c818d16ee234c00590588073099401c403d84ca00f401cc03923f900f601793a3178a019402a8b9c8073099428d91ec80130094083801104ca002401791ed23ee04cc038871b23e100960008025020e01345e9402580022f4c0128011001b020c01b800d0f0e001a01bc14d20ed009673480df01ce01140b1807b041a074c012848125e2246c6e183e10e7a010c0f280490fa209cc456850501625abc721402581ce058c03d81d31bd60fcc0cc847d008e00440ee85d501363c440128d8b1d36370a012ccd501421b7c08f400581060792000c005002200bc10a8091003e00040288021819643e200fc03d00aa01e4687400f862637aa002c011005e0014012801f00a600dc0108e15015e1f7c45b800f1c2a56e47024021804a007c0298037000a028c70c401f804a001400f8021000a009470c4021800a00949ed80a31bf1007e04185051c2a390c01080af012a1f6c3ec87bf0fa6023c04380b70136373c98d8d5e800b017c0008053010608ac00f80c7000a41e41328e430042) (q (ReplayFast.packedGroup 4 0x534008808320ee000e00881d30142000c00280e701be069403b92f301821054009806d000e0b6c12f802f0101001e0fd80d12ec100160008007189a003400481d3002e00141f08039011607ecb9283ab18324f6c5a040058002001c626800d0012074c00b80a1000600145a78b410e76105401c80d123a100160008007189a074c050807f000605b446d800508ce118c3e88dc517f21f5c20a87ad018e3962006c001000e2d349ed8c5a801300040e98017000e3134050800306ee0ffc02b873f0e8e45ec8b7867d081e45f41328b4d13423082003c007000606fc001802f007d001e0178003275606fc05f81d3000e0314020800d001211ac06b94ec801b000c9d581d3018a0104b7180b5025200ac0e64007800e000c24280a525e6001c14d8003275606fc05f84851b8a370c004846b092a00a405182d1000611acb7181bf061a0c24376809d037a056a004c003037e1c1c4eb80bd21e5001e0e980110141000e000800700160004003802f189a00240018b43009e0004619873b003654b4458885b185200ec2c84009800200bc0038c4d001230cc6078c2902de00ec14240098002015462d89591b85001e00f80070006003402a8bd2800f00340018ba30012074c03e80068013000c0068009001e01545e8400f801e01545e0400f825e) (ReplayFast.packedGroup 1 0x3003a001400080071869000e0018106800f0004005400580d2000e00880830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35162 : (runProg 6 (evenMask 217) (s35162,get4 s35162 0) p35162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z6596,(R u1 Z3 1)⟩,⟨Z615,(R Z4702 u126 126),(R (R Z7481 u16 16) u80 80),Z615⟩,⟨Z1430,Z5224,Z1430,Z1430⟩,⟨(R u45 Z2330 45),(R Z5732 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z158,Z3794,(R (R (R Z6792 u16 16) u64 64) u80 80),Z158⟩,⟨Z959,(R Z4824 u126 126),(R Z7726 u64 64),Z959⟩,⟨(R u93 Z1580 93),(R Z5333 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,(R Z4095 u106 106),(R Z6964 u44 44),Z299⟩,⟨Z1127,Z4979,Z1127,Z1127⟩,⟨(R u104 Z1851 104),(R Z5452 u126 126),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6176 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z496,Z4384,(R (R Z7293 u16 16) u80 80),Z496⟩,⟨Z1327,(R (R Z5114 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R (R Z5576 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3182 u64 64),Z6366,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z6670 u64 64),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4736,(R Z7532 u44 44),(R Z718 u80 80)⟩,⟨(R Z1463 u124 124),(R Z5254 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2386 45),(R Z5759 u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z181,Z3861,(R Z6817 u64 64),Z181⟩,⟨Z992,Z4850,(R Z7767 u64 64),Z992⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨(R u49 Z2579 49),Z6024,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4164 u106 106),(R (R Z7068 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1158 24),Z5023,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1879 45),Z5476,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2893,Z6222,Z2893,Z2893⟩⟩,⟨⟨Z525,(R Z4464 u126 126),(R (R Z7398 u16 16) u80 80),Z525⟩,⟨Z1352,Z5143,Z1352,Z1352⟩,⟨Z2219,(R (R Z5607 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3328,(R Z6424 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z6731,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,Z7586,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),Z5279,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2469 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3986,(R Z6867 u44 44),(R u65 Z227 65)⟩,⟨(R u24 Z1008 24),(R (R Z4897 u63 63) u127 127),(R Z7820 u44 44),(R u24 Z1008 24)⟩,⟨Z1737,(R Z5398 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R Z6076 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4254,(R Z7106 u64 64),(R u24 Z365 24)⟩,⟨(R u24 Z1207 24),Z5060,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z1951 104),Z5509,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2965,Z6272,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4555,(R (R Z7419 u16 16) u80 80),Z555⟩,⟨Z1382,(R (R Z5174 u106 106) u120 120),Z1382,Z1382⟩,⟨Z2241,(R (R Z5648 u120 120) u126 126),Z2241,Z2241⟩,⟨Z3403,Z6512,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z6759,(R u1 Z101 1)⟩,⟨Z921,Z4799,(R Z7622 u64 64),Z921⟩,⟨(R u29 Z1507 29),Z5313,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,(R (R Z4046 u63 63) u127 127),Z6912,Z282⟩,⟨(R Z1040 u88 88),(R (R Z4936 u63 63) u127 127),(R Z7847 u64 64),(R Z1040 u88 88)⟩,⟨(R u103 Z1810 103),(R Z5424 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6128,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4326,(R (R (R Z7195 u16 16) u44 44) u80 80),Z455⟩,⟨(R u24 Z1224 24),(R Z5086 u126 126),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5540 u126 126),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z3049 u124 124),(R (R Z6326 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4614 u126 126),(R (R Z7451 u16 16) u80 80),(R Z589 u44 44)⟩,⟨Z1413,(R Z5201 u106 106),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z6636 u44 44),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4716 u120 120) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z5233 u126 126),Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3811,(R Z6799 u44 44),Z163⟩,⟨Z968,Z4829,(R Z7734 u44 44),Z968⟩,⟨(R u93 Z1591 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,(R Z4115 u126 126),(R Z6994 u44 44),Z308⟩,⟨(R Z1142 u88 88),Z4986,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1855 104),Z5459,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2785 u126 126),Z6184,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,(R Z4406 u120 120),(R (R (R Z7300 u16 16) u44 44) u80 80),Z506⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨Z2156,(R (R Z5582 u120 120) u126 126),Z2156,Z2156⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6380,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z6678,(R u1 Z36 1)⟩,⟨Z722,(R (R Z4750 u63 63) u127 127),Z7537,Z722⟩,⟨(R u29 Z1469 29),Z5259,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z185,Z3868,(R Z6841 u44 44),Z185⟩,⟨(R u24 Z996 24),(R Z4857 u126 126),(R Z7779 u44 44),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5369 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6034,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R (R Z4187 u63 63) u127 127),(R (R Z7073 u16 16) u80 80),Z340⟩,⟨Z1193,(R Z5037 u106 106),Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z5489 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,(R (R Z4510 u63 63) u127 127),(R (R (R Z7404 u16 16) u44 44) u80 80),Z539⟩,⟨Z1356,Z5148,Z1356,Z1356⟩,⟨Z2224,(R (R Z5616 u63 63) u127 127),Z2224,Z2224⟩,⟨Z3351,Z6434,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z6735,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4783 u63 63) u127 127),Z7592,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5294 u106 106) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z5842 u63 63) u106 106) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z256,Z4002,(R Z6873 u64 64),Z256⟩,⟨Z1019,Z4904,(R (R Z7826 u44 44) u64 64),Z1019⟩,⟨(R Z1762 u106 106),(R Z5404 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2645 60),Z6086,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u104 Z386 104),Z4265,Z7140,(R u104 Z386 104)⟩,⟨(R u24 Z1211 24),Z5067,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 Z1964 104),(R (R Z5520 u63 63) u127 127),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z560,(R Z4583 u126 126),(R (R Z7435 u16 16) u80 80),Z560⟩,⟨Z1389,(R Z5181 u126 126),Z1389,Z1389⟩,⟨Z2286,Z5654,Z2286,Z2286⟩,⟨Z3422,Z6528,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z6770,(R u65 Z115 65)⟩,⟨Z926,Z4803,(R Z7631 u64 64),Z926⟩,⟨(R u93 Z1527 93),Z5317,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z5871 u63 63) u120 120) u126 126) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z4051,(R (R Z6935 u16 16) u80 80),Z287⟩,⟨(R u93 Z1076 93),(R (R Z4951 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R (R Z5430 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z6142 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z466,Z4336,(R (R (R Z7201 u16 16) u64 64) u80 80),Z466⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5547 u120 120),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z3056 60),(R (R Z6334 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z594,(R (R Z4620 u63 63) u127 127),(R (R Z7458 u16 16) u80 80),Z594⟩,⟨Z1418,(R (R Z5207 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,Z6564,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z6648 u44 44),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4720 u63 63) u120 120) u127 127),Z7495,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R Z5240 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2338 45),(R Z5745 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z167,Z3818,Z6803,Z167⟩,⟨Z983,(R (R Z4837 u63 63) u127 127),(R Z7750 u44 44),Z983⟩,⟨Z1639,Z5347,Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R Z6004 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4132,(R Z7019 u44 44),(R Z323 u39 39)⟩,⟨Z1146,(R (R Z5001 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1859,Z5464,Z1859,Z1859⟩,⟨(R Z2810 u39 39),Z6198,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4418 u63 63) u127 127),Z7309,(R Z510 u106 106)⟩,⟨Z1341,Z5129,Z1341,Z1341⟩,⟨(R Z2160 u44 44),Z5593,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3317,Z6392,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6696,(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4755,Z7552,(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5264 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,(R (R Z5782 u63 63) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3876,Z6851,Z189⟩,⟨(R u24 Z1000 24),(R Z4872 u120 120),(R Z7786 u64 64),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5377,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4202,(R (R Z7078 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R Z1198 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1930,(R Z5497 u126 126),Z1930,Z1930⟩,⟨(R u113 Z2939 113),Z6251,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,(R Z4525 u106 106),(R (R Z7409 u16 16) u80 80),Z544⟩,⟨Z1360,(R Z5155 u126 126),Z1360,Z1360⟩,⟨Z2231,(R (R Z5624 u63 63) u127 127),Z2231,Z2231⟩,⟨Z3359,Z6444,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3674,Z6744,Z87⟩,⟨Z883,Z4788,(R Z7598 u44 44),Z883⟩,⟨(R u93 Z1499 93),(R Z5301 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z5848 u106 106) u120 120) u126 126),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z265,Z4016,Z6879,Z265⟩,⟨Z1029,Z4916,(R (R Z7831 u44 44) u64 64),Z1029⟩,⟨(R Z1786 u39 39),(R (R Z5411 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z408 1),(R Z4298 u120 120),(R Z7154 u44 44),(R u1 Z408 1)⟩,⟨(R u24 Z1215 24),(R (R Z5072 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1975,(R Z5528 u120 120),Z1975,Z1975⟩,⟨(R u60 Z3007 60),(R (R Z6306 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z564,(R Z4593 u106 106),(R (R Z7441 u16 16) u80 80),Z564⟩,⟨Z1402,(R (R Z5188 u120 120) u126 126),Z1402,Z1402⟩,⟨(R Z2293 u124 124),(R Z5661 u126 126),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3433,Z6536,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R (R Z6782 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z931,(R Z4811 u126 126),(R Z7712 u44 44),Z931⟩,⟨(R u93 Z1532 93),Z5322,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z5960,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z4064,(R (R Z6940 u16 16) u80 80),Z291⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5439 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2748,Z6150,Z2748,Z2748⟩⟩,⟨⟨Z476,(R Z4356 u120 120),(R Z7250 u44 44),Z476⟩,⟨(R u93 Z1293 93),(R Z5098 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5554,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6344 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z601,(R (R Z4667 u106 106) u126 126),(R (R (R Z7470 u16 16) u44 44) u80 80),Z601⟩,⟨(R u60 Z1422 60),Z5213,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),(R Z5710 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,Z6578,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,Z6660,(R u65 Z27 65)⟩,⟨(R Z694 u16 16),(R (R (R Z4732 u63 63) u126 126) u127 127),Z7517,(R Z694 u16 16)⟩,⟨Z1453,(R Z5245 u126 126),Z1453,Z1453⟩,⟨(R u109 Z2364 109),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z175,Z3825,Z6809,Z175⟩,⟨Z988,Z4844,Z7756,Z988⟩,⟨(R Z1655 u80 80),Z5358,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z4151,Z7058,Z329⟩,⟨(R u24 Z1151 24),(R Z5014 u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 Z1863 104),(R Z5471 u126 126),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2841,Z6210,Z2841,Z2841⟩⟩,⟨⟨Z518,(R Z4444 u106 106),(R Z7369 u64 64),Z518⟩,⟨Z1347,(R (R Z5137 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2209,Z5599,Z2209,Z2209⟩,⟨Z3321,Z6412,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z6708 u64 64),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R Z4766 u126 126),(R Z7563 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5271,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z5801 u63 63) u106 106) u127 127),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z193,Z3881,(R Z6855 u64 64),Z193⟩,⟨Z1004,(R (R Z4887 u106 106) u126 126),Z7794,Z1004⟩,⟨Z1729,(R Z5383 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2613 113),Z6062,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R Z4246 u126 126),(R Z7094 u64 64),Z353⟩,⟨(R u24 Z1203 24),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1944,(R (R Z5502 u63 63) u127 127),Z1944,Z1944⟩,⟨Z2952,Z6258,Z2952,Z2952⟩⟩,⟨⟨Z548,(R (R Z4549 u63 63) u127 127),(R (R Z7414 u16 16) u80 80),Z548⟩,⟨Z1370,(R Z5161 u120 120),Z1370,Z1370⟩,⟨Z2237,(R (R (R Z5637 u63 63) u106 106) u127 127),Z2237,Z2237⟩,⟨Z3382,Z6498,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z6749 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z906,Z4794,(R Z7614 u44 44),Z906⟩,⟨(R u29 Z1503 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R Z5855 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,(R Z4034 u120 120),(R Z6883 u64 64),Z275⟩,⟨(R Z1036 u88 88),Z4924,Z7840,(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),Z5419,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R Z7172 u64 64),(R u65 Z440 65)⟩,⟨(R u24 Z1219 24),Z5077,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5533,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3045,(R (R Z6314 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z573,Z4602,(R (R Z7447 u16 16) u80 80),Z573⟩,⟨Z1409,Z5194,Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z5673 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3454,Z6548,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z6787 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z936,Z4817,(R (R Z7717 u44 44) u64 64),Z936⟩,⟨(R u29 Z1555 29),Z5328,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z4083,(R (R (R Z6945 u16 16) u64 64) u80 80),Z295⟩,⟨(R u24 Z1108 24),Z4974,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1847,Z5445,Z1847,Z1847⟩,⟨Z2754,Z6160,Z2754,Z2754⟩⟩,⟨⟨Z483,(R (R Z4366 u63 63) u127 127),(R Z7273 u44 44),Z483⟩,⟨Z1311,Z5104,Z1311,Z1311⟩,⟨(R u104 Z2074 104),(R (R Z5568 u106 106) u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6352,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z611,(R (R (R Z4672 u63 63) u106 106) u127 127),(R (R Z7474 u16 16) u80 80),Z611⟩,⟨(R u60 Z1426 60),(R Z5220 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),(R Z5718 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,Z6586,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R Z6600 u64 64),(R u1 Z4 1)⟩,⟨(R Z616 u80 80),(R (R Z4707 u63 63) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5228 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),(R Z5733 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z159,Z3799,Z6793,Z159⟩,⟨Z960,(R (R Z4825 u63 63) u127 127),(R Z7729 u64 64),Z960⟩,⟨(R u93 Z1581 93),Z5335,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z5986,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z4104,(R Z6970 u64 64),Z300⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z1852,(R (R Z5453 u63 63) u127 127),Z1852,Z1852⟩,⟨(R (R Z2782 u120 120) u126 126),Z6178,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z497,Z4388,(R (R Z7294 u16 16) u80 80),Z497⟩,⟨Z1329,Z5116,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z5577 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3183,Z6368,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z6672 u64 64),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4738,Z7534,(R Z719 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5256 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z5760 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z182,Z3863,Z6833,Z182⟩,⟨Z993,(R Z4852 u106 106),(R Z7776 u44 44),Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5364,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6026 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,(R Z4183 u126 126),(R (R Z7069 u16 16) u80 80),Z334⟩,⟨Z1167,(R Z5027 u126 126),Z1167,Z1167⟩,⟨(R u45 Z1880 45),(R Z5477 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2895 49),Z6224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z529,(R (R Z4466 u63 63) u127 127),(R (R Z7400 u16 16) u80 80),Z529⟩,⟨Z1353,(R Z5144 u120 120),Z1353,Z1353⟩,⟨Z2220,(R Z5610 u106 106),Z2220,Z2220⟩,⟨Z3333,Z6426,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,Z6732,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4777 u106 106),(R Z7587 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5283 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2472 104),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,(R (R Z6868 u44 44) u64 64),(R u65 Z232 65)⟩,⟨Z1009,(R (R Z4899 u120 120) u126 126),(R Z7821 u44 44),Z1009⟩,⟨(R Z1759 u106 106),(R (R Z5401 u106 106) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2626,Z6078,Z2626,Z2626⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4256,(R Z7127 u64 64),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1208 24),Z5062,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 Z1961 104),Z5510,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6278,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4556,(R (R Z7420 u16 16) u80 80),Z556⟩,⟨Z1383,(R (R Z5176 u106 106) u126 126),Z1383,Z1383⟩,⟨Z2273,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2273,Z2273⟩,⟨Z3412,Z6518,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z6760,(R u1 Z102 1)⟩,⟨Z922,Z4800,Z7623,Z922⟩,⟨(R u29 Z1508 29),Z5314,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R Z5864 u120 120) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,(R (R Z4047 u63 63) u127 127),(R (R Z6917 u16 16) u80 80),Z284⟩,⟨(R Z1041 u88 88),Z4939,(R Z7850 u64 64),(R Z1041 u88 88)⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6130,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z4332,(R (R Z7196 u16 16) u80 80),Z459⟩,⟨Z1254,(R (R Z5087 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R (R Z5541 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6328 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4615 u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨Z1414,Z5203,Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,Z6558,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R Z6638 u44 44),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4717 u63 63) u120 120) u127 127),Z7490,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1441,(R (R Z5234 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u45 Z2335 45),(R Z5741 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z164,Z3813,Z6800,Z164⟩,⟨Z970,(R Z4831 u106 106),(R Z7740 u64 64),Z970⟩,⟨(R u93 Z1593 93),Z5341,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z5994,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,(R (R Z4118 u63 63) u127 127),(R Z7002 u44 44),Z314⟩,⟨(R Z1143 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1856 104),(R Z5460 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6190,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4407 u120 120),(R (R Z7301 u16 16) u80 80),(R Z507 u106 106)⟩,⟨Z1335,(R Z5125 u126 126),Z1335,Z1335⟩,⟨(R Z2157 u44 44),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6382,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z6680,(R u1 Z37 1)⟩,⟨Z724,Z4752,(R Z7538 u64 64),Z724⟩,⟨(R u29 Z1471 29),(R Z5261 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5778 u63 63) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z186,Z3873,Z6843,Z186⟩,⟨Z997,(R (R Z4858 u63 63) u127 127),(R Z7780 u44 44),Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5371 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6036,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4188 u63 63) u127 127),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u103 Z341 103)⟩,⟨(R Z1195 u88 88),(R (R (R Z5041 u63 63) u106 106) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5490 u106 106) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2928 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,(R (R Z4512 u63 63) u127 127),(R (R Z7405 u16 16) u80 80),Z541⟩,⟨Z1357,(R Z5150 u106 106),Z1357,Z1357⟩,⟨Z2225,(R Z5618 u106 106),Z2225,Z2225⟩,⟨Z3352,Z6436,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z6739,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4784,Z7593,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5296 u106 106) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z5843 u106 106) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z4006,Z6875,Z261⟩,⟨Z1023,Z4907,(R Z7828 u44 44),Z1023⟩,⟨(R Z1763 u106 106),(R (R Z5407 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2646 60),Z6088,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u104 Z392 104),Z4276,Z7143,(R u104 Z392 104)⟩,⟨(R u24 Z1212 24),Z5068,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 Z1965 104),(R Z5525 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6296 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z561,(R Z4584 u126 126),(R (R (R Z7437 u16 16) u44 44) u80 80),Z561⟩,⟨Z1394,(R (R Z5182 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5656 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3424,(R Z6530 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z6775,(R u65 Z116 65)⟩,⟨Z927,Z4804,(R Z7696 u64 64),Z927⟩,⟨(R u93 Z1528 93),Z5318,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z5954,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z4054,(R (R Z6936 u16 16) u80 80),Z288⟩,⟨(R u93 Z1077 93),Z4952,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨Z2731,(R Z6144 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z471,(R Z4342 u106 106),(R Z7208 u44 44),Z471⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5549 u126 126),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z3061 60),(R (R Z6336 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z595,(R Z4656 u106 106),(R (R (R Z7460 u16 16) u64 64) u80 80),Z595⟩,⟨Z1419,Z5208,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,(R Z6568 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z6654,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4729 u63 63) u126 126) u127 127),Z7498,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1447,Z5241,Z1447,Z1447⟩,⟨(R u45 Z2339 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z172,Z3821,(R Z6805 u64 64),Z172⟩,⟨Z984,Z4838,(R Z7751 u44 44),Z984⟩,⟨Z1645,(R Z5350 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4136,(R Z7033 u64 64),(R Z324 u39 39)⟩,⟨(R Z1147 u88 88),(R Z5005 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R Z5466 u106 106),Z1860,Z1860⟩,⟨(R u103 Z2829 103),Z6200,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z511 u106 106),Z4426,Z7321,(R Z511 u106 106)⟩,⟨Z1343,(R Z5131 u106 106),Z1343,Z1343⟩,⟨Z2161,(R Z5596 u126 126),Z2161,Z2161⟩,⟨Z3318,Z6394,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z6698 u64 64),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z4758,Z7554,(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5266 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z5785 u63 63) u120 120) u127 127),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z190,Z3877,Z6852,Z190⟩,⟨(R u24 Z1001 24),(R Z4874 u126 126),Z7788,(R u24 Z1001 24)⟩,⟨Z1712,(R Z5378 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6050,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4206,(R (R Z7079 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R Z1199 u88 88),(R Z5047 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1934,(R (R Z5498 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2942,Z6252,Z2942,Z2942⟩⟩,⟨⟨Z545,(R Z4526 u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),Z545⟩,⟨Z1363,(R (R Z5156 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2232,(R Z5633 u106 106),Z2232,Z2232⟩,⟨Z3372,(R Z6448 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z6745,Z88⟩,⟨Z894,Z4789,Z7600,Z894⟩,⟨Z1500,(R (R Z5302 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,(R Z4022 u106 106),(R Z6880 u64 64),Z267⟩,⟨Z1030,(R (R Z4920 u63 63) u127 127),(R (R Z7832 u44 44) u64 64),Z1030⟩,⟨(R Z1787 u39 39),(R (R Z5413 u120 120) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2664,Z6102,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z420 1),(R Z4306 u126 126),(R (R Z7157 u44 44) u64 64),(R u1 Z420 1)⟩,⟨(R u24 Z1216 24),Z5073,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5530 u126 126),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z3009 60),(R (R Z6308 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,(R Z4594 u106 106),(R (R (R Z7443 u16 16) u64 64) u80 80),Z565⟩,⟨Z1406,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1406,Z1406⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5662 u63 63) u127 127),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3434,(R Z6542 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z6783 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z932,(R (R Z4812 u63 63) u127 127),(R Z7713 u44 44),Z932⟩,⟨(R u93 Z1534 93),(R Z5323 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z5962,Z2522,Z2522⟩⟩,⟨⟨Z292,Z4070,(R (R Z6941 u16 16) u80 80),Z292⟩,⟨(R u24 Z1099 24),(R (R Z4965 u63 63) u127 127),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5441 u126 126),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2749,Z6154,Z2749,Z2749⟩⟩,⟨⟨Z477,(R Z4362 u126 126),(R Z7258 u44 44),Z477⟩,⟨(R u93 Z1299 93),(R Z5100 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2067 104),(R Z5555 u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4668 u106 106) u126 126),(R (R (R Z7471 u16 16) u44 44) u80 80),Z605⟩,⟨(R u60 Z1423 60),(R Z5215 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z5713 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,Z6580,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,Z6662,(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4733,Z7519,(R Z695 u16 16)⟩,⟨Z1456,(R (R Z5246 u63 63) u127 127),Z1456,Z1456⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z5754 u106 106),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z176,Z3830,(R Z6811 u44 44),Z176⟩,⟨Z989,(R Z4847 u126 126),(R Z7758 u64 64),Z989⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5359 u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z6014,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z330 103),Z4152,Z7059,(R u103 Z330 103)⟩,⟨(R u24 Z1154 24),Z5016,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1864,(R (R Z5472 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u24 Z2844 24),Z6212,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z519,Z4452,(R Z7381 u44 44),Z519⟩,⟨Z1348,Z5138,Z1348,Z1348⟩,⟨(R Z2212 u44 44),(R Z5601 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z6414,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z6712 u64 64),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),(R (R Z4767 u63 63) u127 127),(R Z7565 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5275 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z5806 u63 63) u127 127),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z194,Z3922,(R Z6863 u44 44),Z194⟩,⟨Z1005,(R (R (R Z4888 u63 63) u106 106) u127 127),(R Z7795 u64 64),Z1005⟩,⟨Z1730,Z5385,Z1730,Z1730⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R (R Z4250 u63 63) u127 127),Z7097,Z354⟩,⟨(R u24 Z1204 24),(R (R (R Z5056 u63 63) u126 126) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1945 u40 40),(R (R Z5504 u120 120) u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z2958 60),Z6260,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,(R (R Z4550 u63 63) u127 127),(R (R (R Z7416 u16 16) u44 44) u80 80),Z550⟩,⟨Z1375,(R Z5163 u126 126),Z1375,Z1375⟩,⟨Z2238,(R (R Z5642 u63 63) u127 127),Z2238,Z2238⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z6750,(R u1 Z92 1)⟩,⟨Z907,(R Z4795 u120 120),(R Z7615 u44 44),Z907⟩,⟨(R u29 Z1504 29),(R (R Z5308 u120 120) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,(R Z4036 u120 120),(R (R Z6886 u16 16) u80 80),Z276⟩,⟨(R Z1037 u88 88),Z4925,(R Z7841 u64 64),(R Z1037 u88 88)⟩,⟨(R u103 Z1796 103),Z5420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2677 u120 120),Z6114,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4316,(R (R Z7189 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u24 Z1220 24),Z5079,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5535 u106 106),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6316 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4604,(R (R Z7448 u16 16) u80 80),Z579⟩,⟨Z1410,Z5196,Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R Z5678 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3455,Z6550,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R (R Z6788 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z941,(R Z4819 u106 106),Z7718,Z941⟩,⟨(R u29 Z1556 29),Z5329,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z4084,(R Z6952 u44 44),Z296⟩,⟨(R u24 Z1111 24),(R Z4975 u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1848,(R Z5447 u106 106),Z1848,Z1848⟩,⟨Z2757,Z6164,Z2757,Z2757⟩⟩,⟨⟨Z486,(R (R Z4368 u63 63) u127 127),(R Z7275 u44 44),Z486⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5570 u106 106) u126 126),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6358,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4690 u63 63) u127 127),(R (R Z7476 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1427,(R (R Z5221 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2326 109),Z5720,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,Z6588,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z6630 u44 44),(R u1 Z8 1)⟩,⟨(R Z617 u80 80),(R (R Z4708 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),Z5230,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2332 45),(R (R Z5734 u106 106) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z160,Z3800,Z6795,Z160⟩,⟨Z962,Z4826,(R Z7731 u64 64),Z962⟩,⟨(R u93 Z1582 93),(R Z5336 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z5988,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z302,(R Z4108 u120 120),(R Z6985 u44 44),Z302⟩,⟨Z1139,Z4981,Z1139,Z1139⟩,⟨Z1853,Z5455,Z1853,Z1853⟩,⟨(R Z2783 u120 120),Z6180,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z499,(R Z4394 u106 106),(R (R Z7297 u16 16) u80 80),Z499⟩,⟨Z1330,Z5117,Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R Z5579 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z6374 u44 44),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z6674,(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z4739,Z7535,(R Z720 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5257 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2409 109),(R (R Z5770 u106 106) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z183,Z3864,Z6834,Z183⟩,⟨(R u24 Z994 24),Z4854,(R Z7777 u44 44),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6028 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4184 u126 126),(R (R Z7071 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1187,(R (R Z5028 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5479 u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2902 49),Z6226,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z531,Z4476,(R (R Z7401 u16 16) u80 80),Z531⟩,⟨Z1354,(R Z5146 u126 126),Z1354,Z1354⟩,⟨Z2222,(R Z5613 u120 120),Z2222,Z2222⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R Z6733 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4779,Z7588,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2475 104),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z244,Z3992,Z6869,Z244⟩,⟨Z1017,(R (R (R Z4900 u63 63) u120 120) u127 127),(R (R Z7822 u44 44) u64 64),Z1017⟩,⟨(R Z1760 u106 106),(R (R (R Z5402 u63 63) u106 106) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2628,Z6080,Z2628,Z2628⟩⟩,⟨⟨Z380,Z4258,(R Z7136 u64 64),Z380⟩,⟨(R u24 Z1209 24),Z5063,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 Z1962 104),Z5516,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6280,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R Z4563 u106 106),(R (R (R Z7422 u16 16) u64 64) u80 80),Z557⟩,⟨Z1384,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1384,Z1384⟩,⟨Z2275,(R (R (R Z5652 u63 63) u126 126) u127 127),Z2275,Z2275⟩,⟨Z3413,Z6520,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R (R Z6764 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z923,Z4801,(R Z7626 u64 64),Z923⟩,⟨(R u29 Z1509 29),Z5315,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,(R (R Z4048 u63 63) u127 127),(R (R Z6932 u16 16) u80 80),Z285⟩,⟨(R u29 Z1044 29),Z4941,(R Z7851 u64 64),(R u29 Z1044 29)⟩,⟨Z1818,(R Z5427 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,Z4333,(R (R Z7197 u16 16) u80 80),Z460⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z5542,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3051 u127 127),(R (R Z6330 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4616 u126 126),(R (R (R Z7454 u16 16) u44 44) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨Z1416,(R Z5204 u120 120),Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R Z5698 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z6560,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z6640 u44 44),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4718 u63 63) u120 120) u127 127),Z7491,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5235,Z1442,Z1442⟩,⟨(R u45 Z2336 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3816,Z6801,Z165⟩,⟨Z972,Z4833,(R Z7748 u44 44),Z972⟩,⟨Z1606,Z5342,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z4126,(R Z7016 u44 44),Z317⟩,⟨(R Z1144 u88 88),Z4991,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1857 104),(R Z5462 u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2787,Z6192,Z2787,Z2787⟩⟩,⟨⟨(R Z508 u106 106),(R Z4408 u120 120),(R (R Z7302 u16 16) u80 80),(R Z508 u106 106)⟩,⟨Z1336,(R (R Z5126 u63 63) u127 127),Z1336,Z1336⟩,⟨(R Z2158 u44 44),(R (R (R Z5586 u63 63) u126 126) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6386,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z6688 u64 64),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z4753,(R Z7547 u44 44),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z5779 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z187,Z3874,(R Z6847 u64 64),Z187⟩,⟨Z998,Z4859,(R (R Z7781 u44 44) u64 64),Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5372 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6038,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4190,(R (R Z7076 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R Z1196 u88 88),(R Z5043 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),Z6238,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z4513,(R (R Z7406 u16 16) u80 80),Z542⟩,⟨Z1358,Z5152,Z1358,Z1358⟩,⟨Z2229,(R Z5621 u120 120),Z2229,Z2229⟩,⟨Z3353,Z6438,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z6741 u44 44),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4785,Z7595,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),(R (R Z5845 u106 106) u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z262,Z4010,(R Z6877 u64 64),Z262⟩,⟨Z1024,Z4910,(R (R Z7829 u44 44) u64 64),Z1024⟩,⟨Z1765,(R Z5408 u120 120),Z1765,Z1765⟩,⟨Z2647,Z6090,Z2647,Z2647⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4278,(R Z7144 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),(R Z5069 u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z1966 104),Z5526,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6298 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,(R (R Z4587 u63 63) u127 127),(R (R Z7438 u16 16) u80 80),Z562⟩,⟨Z1395,(R Z5183 u120 120),Z1395,Z1395⟩,⟨(R (R Z2291 u106 106) u124 124),Z5658,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3427,(R Z6532 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R (R Z6779 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z929,(R Z4806 u106 106),(R Z7698 u44 44),Z929⟩,⟨(R u93 Z1529 93),(R Z5320 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z4058,(R (R Z6937 u16 16) u80 80),Z289⟩,⟨(R u93 Z1082 93),Z4957,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5436 u106 106),Z1834,Z1834⟩,⟨Z2734,Z6146,Z2734,Z2734⟩⟩,⟨⟨Z472,(R Z4344 u106 106),(R Z7220 u44 44),Z472⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5550 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 Z3067 60),(R (R Z6338 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,(R (R Z4660 u106 106) u120 120),(R (R (R Z7468 u16 16) u44 44) u80 80),Z599⟩,⟨(R u60 Z1420 60),Z5210,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,(R Z6574 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z6656,(R u65 Z25 65)⟩,⟨Z671,(R (R (R Z4730 u63 63) u126 126) u127 127),(R Z7500 u64 64),Z671⟩,⟨Z1450,Z5242,Z1450,Z1450⟩,⟨(R u109 Z2357 109),(R (R Z5748 u120 120) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z173,Z3823,Z6807,Z173⟩,⟨Z985,Z4839,(R (R Z7753 u44 44) u64 64),Z985⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5351 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4138,(R (R Z7038 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R u104 Z1861 104),Z5468,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u103 Z2832 103),(R Z6206 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z512,Z4432,Z7323,Z512⟩,⟨Z1344,Z5133,Z1344,Z1344⟩,⟨(R Z2162 u44 44),(R (R Z5597 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3319,Z6408,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z6700 u64 64),(R u1 Z42 1)⟩,⟨Z767,(R Z4761 u106 106),(R Z7556 u64 64),Z767⟩,⟨(R u93 Z1485 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z5788 u63 63) u126 126) u127 127),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z191,Z3878,Z6853,Z191⟩,⟨(R u24 Z1002 24),(R (R Z4875 u63 63) u127 127),(R Z7790 u64 64),(R u24 Z1002 24)⟩,⟨Z1723,(R Z5380 u126 126),Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6052,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4226 u106 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z346 103)⟩,⟨Z1200,(R Z5049 u126 126),Z1200,Z1200⟩,⟨Z1941,(R Z5499 u120 120),Z1941,Z1941⟩,⟨Z2946,Z6254,Z2946,Z2946⟩⟩,⟨⟨Z546,(R Z4545 u126 126),(R (R Z7412 u16 16) u80 80),Z546⟩,⟨Z1368,(R Z5158 u106 106),Z1368,Z1368⟩,⟨Z2235,(R (R Z5634 u106 106) u120 120),Z2235,Z2235⟩,⟨Z3373,Z6494,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z6746,(R u1 Z89 1)⟩,⟨Z904,Z4790,Z7601,Z904⟩,⟨(R u29 Z1501 29),(R Z5303 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z5852 u63 63) u106 106) u126 126) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,(R Z4024 u106 106),Z6881,Z268⟩,⟨Z1031,Z4921,(R Z7836 u64 64),Z1031⟩,⟨(R Z1788 u39 39),(R (R (R Z5414 u63 63) u120 120) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2670,Z6106,Z2670,Z2670⟩⟩,⟨⟨Z429,(R (R Z4310 u63 63) u127 127),(R Z7166 u64 64),Z429⟩,⟨(R u24 Z1217 24),Z5074,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5531 u63 63) u127 127),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3019,(R (R Z6310 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z567,(R Z4595 u106 106),(R (R Z7444 u16 16) u80 80),Z567⟩,⟨Z1407,(R (R (R Z5192 u63 63) u126 126) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z5668 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3437,(R Z6544 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z6784 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z933,Z4815,(R Z7715 u44 44),Z933⟩,⟨Z1553,(R Z5325 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z5964,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z4072,(R (R Z6942 u16 16) u80 80),Z293⟩,⟨(R u24 Z1106 24),Z4967,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1845 104),(R (R Z5442 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,Z6156,Z2750,Z2750⟩⟩,⟨⟨Z478,(R Z4363 u126 126),Z7260,Z478⟩,⟨Z1304,(R (R Z5101 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u104 Z2069 104),(R (R Z5558 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z4670 u63 63) u106 106) u127 127),(R (R (R Z7472 u16 16) u44 44) u80 80),Z606⟩,⟨Z1424,Z5216,Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z5715 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,Z6582,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z6666,(R u65 Z29 65)⟩,⟨Z696,Z4734,(R Z7521 u64 64),Z696⟩,⟨(R Z1461 u124 124),Z5247,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2382,Z5756,Z2382,Z2382⟩⟩,⟨⟨Z178,Z3854,Z6812,Z178⟩,⟨(R u24 Z990 24),(R (R Z4848 u63 63) u127 127),(R Z7762 u64 64),(R u24 Z990 24)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5361 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6016,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,(R Z4162 u106 106),Z7066,Z331⟩,⟨(R u24 Z1155 24),(R Z5019 u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1868,(R Z5474 u106 106),Z1868,Z1868⟩,⟨(R u24 Z2847 24),Z6214,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z522,(R Z4454 u120 120),(R (R Z7382 u44 44) u64 64),Z522⟩,⟨Z1349,Z5139,Z1349,Z1349⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨Z3325,Z6416,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R (R Z6716 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4768,(R Z7581 u44 44),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z5807 u120 120),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3954,(R Z6864 u44 44),(R u1 Z195 1)⟩,⟨(R u24 Z1006 24),(R (R Z4893 u63 63) u127 127),(R Z7796 u64 64),(R u24 Z1006 24)⟩,⟨Z1735,(R Z5388 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6068,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4251 u63 63) u127 127),Z7098,(R u24 Z356 24)⟩,⟨(R u24 Z1205 24),Z5057,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1946 u40 40),(R (R (R Z5505 u63 63) u120 120) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z2959 60),(R Z6268 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,(R (R Z4551 u63 63) u127 127),(R (R Z7417 u16 16) u80 80),Z551⟩,⟨Z1380,(R (R Z5164 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2239,(R Z5645 u126 126),Z2239,Z2239⟩,⟨Z3385,(R Z6508 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,Z6751,(R u1 Z99 1)⟩,⟨Z908,(R Z4797 u126 126),(R Z7616 u44 44),Z908⟩,⟨(R u29 Z1505 29),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z5858 u120 120) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,(R Z4042 u126 126),(R (R Z6902 u16 16) u80 80),Z277⟩,⟨(R Z1038 u88 88),(R Z4933 u120 120),(R Z7842 u64 64),(R Z1038 u88 88)⟩,⟨(R u103 Z1808 103),Z5421,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2678 u124 124),Z6118,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4318,(R (R Z7192 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u24 Z1221 24),(R Z5081 u106 106),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5537,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6322 u16 16) u44 44) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4606 u120 120),(R (R Z7449 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1411,Z5197,Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3456,Z6552,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3774,(R (R Z6789 u16 16) u80 80),Z139⟩,⟨Z957,Z4821,Z7720,Z957⟩,⟨(R u29 Z1565 29),Z5330,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z4087,Z6956,Z297⟩,⟨Z1114,(R Z4977 u126 126),Z1114,Z1114⟩,⟨(R u104 Z1849 104),Z5448,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2770,Z6170,Z2770,Z2770⟩⟩,⟨⟨Z488,Z4370,Z7280,Z488⟩,⟨Z1322,(R Z5111 u120 120),Z1322,Z1322⟩,⟨Z2083,(R (R (R Z5571 u63 63) u106 106) u127 127),Z2083,Z2083⟩,⟨(R Z3179 u64 64),Z6360,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4691 u63 63) u127 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1428 60),Z5222,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2328 109),(R Z5723 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,Z6590,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z6632 u44 44),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4714 u120 120) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1433 60),(R Z5231 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2333 45),(R (R Z5736 u106 106) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z162,Z3810,Z6797,Z162⟩,⟨Z967,Z4827,(R Z7732 u64 64),Z967⟩,⟨(R u93 Z1590 93),(R Z5338 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z5990,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z303,(R Z4114 u126 126),Z6987,Z303⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨Z1854,Z5458,Z1854,Z1854⟩,⟨(R (R Z2784 u120 120) u126 126),Z6182,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z502,(R Z4405 u120 120),(R (R Z7298 u16 16) u80 80),Z502⟩,⟨Z1331,Z5118,Z1331,Z1331⟩,⟨(R Z2133 u106 106),(R (R Z5580 u63 63) u127 127),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),Z6378,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z6676,Z35⟩,⟨(R Z721 u80 80),(R Z4744 u106 106),Z7536,(R Z721 u80 80)⟩,⟨(R u29 Z1468 29),Z5258,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5772 u106 106) u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z184,Z3866,(R Z6838 u64 64),Z184⟩,⟨(R u24 Z995 24),(R Z4855 u120 120),(R Z7778 u44 44),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6030,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4186 u63 63) u127 127),(R (R Z7072 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1192,(R Z5036 u106 106),Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R (R Z5480 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R Z6232 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,(R Z4498 u120 120),(R (R Z7402 u16 16) u80 80),Z536⟩,⟨Z1355,(R (R Z5147 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2223,(R Z5615 u126 126),Z2223,Z2223⟩,⟨Z3339,Z6430,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z6734,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4782 u126 126),(R Z7590 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5292 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2478 104),(R Z5838 u106 106),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z247,Z3994,Z6871,Z247⟩,⟨Z1018,(R (R (R Z4903 u63 63) u126 126) u127 127),(R Z7824 u44 44),Z1018⟩,⟨Z1761,Z5403,Z1761,Z1761⟩,⟨(R u60 Z2637 60),Z6082,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u104 Z383 104),Z4262,(R Z7138 u44 44),(R u104 Z383 104)⟩,⟨(R u24 Z1210 24),(R Z5066 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 Z1963 104),(R Z5517 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6288,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z559,(R Z4576 u120 120),(R (R Z7434 u16 16) u80 80),Z559⟩,⟨Z1385,(R Z5179 u120 120),Z1385,Z1385⟩,⟨Z2277,Z5653,Z2277,Z2277⟩,⟨Z3417,Z6524,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z6766,(R u1 Z104 1)⟩,⟨Z924,Z4802,(R Z7629 u64 64),Z924⟩,⟨(R u29 Z1510 29),Z5316,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5868 u63 63) u126 126) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z4050,(R (R Z6933 u16 16) u80 80),Z286⟩,⟨(R u93 Z1070 93),Z4947,(R Z7852 u64 64),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5429 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6136,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z4334,(R (R Z7199 u16 16) u80 80),Z465⟩,⟨Z1278,Z5089,Z1278,Z1278⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5546,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z3054 60),(R (R Z6332 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,(R (R Z4619 u63 63) u127 127),(R (R Z7455 u16 16) u80 80),Z593⟩,⟨(R u60 Z1417 60),(R Z5206 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),(R Z5700 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,Z6562,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z6644 u44 44),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4719 u63 63) u120 120) u127 127),Z7492,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,Z5236,Z1444,Z1444⟩,⟨(R u45 Z2337 45),(R Z5743 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z166,Z3817,Z6802,Z166⟩,⟨Z979,(R Z4836 u126 126),(R Z7749 u44 44),Z979⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5345 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6002 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z4130,(R Z7017 u44 44),Z321⟩,⟨(R Z1145 u88 88),Z4997,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R (R Z5463 u63 63) u127 127),Z1858,Z1858⟩,⟨(R Z2809 u63 63),Z6194,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4417 u63 63) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z509 u106 106)⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨(R Z2159 u44 44),Z5587,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6390,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6692,(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4754,(R Z7549 u44 44),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),Z5263,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5781 u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z188,Z3875,(R Z6849 u44 44),Z188⟩,⟨Z999,(R (R Z4867 u63 63) u127 127),Z7784,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4194,(R (R Z7077 u16 16) u80 80),Z343⟩,⟨(R Z1197 u88 88),(R Z5045 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,(R Z5495 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z6244,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z4516,(R (R Z7408 u16 16) u80 80),Z543⟩,⟨Z1359,(R Z5153 u120 120),Z1359,Z1359⟩,⟨Z2230,(R Z5623 u126 126),Z2230,Z2230⟩,⟨Z3357,Z6440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,Z6743,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4787,(R Z7596 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5299 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z263,Z4012,Z6878,Z263⟩,⟨Z1025,Z4911,(R Z7830 u44 44),Z1025⟩,⟨Z1774,(R Z5410 u126 126),Z1774,Z1774⟩,⟨(R u60 Z2648 60),Z6092,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z406,Z4296,(R Z7153 u44 44),Z406⟩,⟨(R u24 Z1214 24),(R Z5071 u126 126),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨Z2999,(R (R Z6300 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z563,(R (R Z4588 u63 63) u127 127),(R (R Z7439 u16 16) u80 80),Z563⟩,⟨Z1396,(R (R Z5186 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5659 u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3432,Z6534,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R (R Z6780 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z930,(R Z4809 u120 120),(R Z7704 u64 64),Z930⟩,⟨(R u93 Z1531 93),Z5321,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z5958,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z4062,(R (R (R Z6939 u16 16) u44 44) u80 80),Z290⟩,⟨Z1091,(R Z4959 u106 106),Z1091,Z1091⟩,⟨(R (R Z1839 u40 40) u44 44),Z5438,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2742,Z6148,Z2742,Z2742⟩⟩,⟨⟨Z475,(R Z4354 u120 120),Z7245,Z475⟩,⟨(R u93 Z1292 93),(R Z5095 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5552 u106 106),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6340 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z600,(R (R Z4666 u106 106) u126 126),(R (R (R Z7469 u16 16) u44 44) u80 80),Z600⟩,⟨Z1421,Z5211,Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z5708,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,(R Z6576 u44 44),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z6658,(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4731 u63 63) u126 126) u127 127),Z7516,(R Z693 u16 16)⟩,⟨Z1451,(R Z5243 u120 120),Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z174,Z3824,Z6808,Z174⟩,⟨Z986,(R Z4842 u106 106),Z7754,Z986⟩,⟨(R Z1654 u88 88),Z5352,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z4146,(R (R Z7053 u16 16) u80 80),Z328⟩,⟨(R u24 Z1149 24),(R (R Z5011 u63 63) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z1862 104),(R Z5469 u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6208 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z517,(R Z4442 u106 106),Z7351,Z517⟩,⟨Z1345,(R Z5136 u126 126),Z1345,Z1345⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨Z3320,Z6410,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z6704,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4764 u120 120),(R Z7560 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5270 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5800 u106 106) u126 126),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z192,Z3879,Z6854,Z192⟩,⟨Z1003,(R Z4884 u106 106),(R Z7793 u64 64),Z1003⟩,⟨Z1725,(R (R Z5381 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R Z4238 u120 120),Z7086,Z347⟩,⟨(R u24 Z1202 24),(R (R Z5050 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1943,(R Z5501 u126 126),Z1943,Z1943⟩,⟨(R u60 Z2947 60),Z6256,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z547,(R Z4546 u126 126),(R (R Z7413 u16 16) u80 80),Z547⟩,⟨Z1369,Z5160,Z1369,Z1369⟩,⟨Z2236,(R (R Z5636 u106 106) u126 126),Z2236,Z2236⟩,⟨Z3375,Z6496,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z6747 u64 64),(R u1 Z90 1)⟩,⟨Z905,(R Z4792 u106 106),(R Z7604 u64 64),Z905⟩,⟨(R u29 Z1502 29),(R Z5305 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z5853 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z4032,(R Z6882 u64 64),Z270⟩,⟨Z1035,Z4923,(R Z7839 u64 64),Z1035⟩,⟨Z1789,(R (R (R Z5417 u63 63) u126 126) u127 127),Z1789,Z1789⟩,⟨(R (R Z2675 u120 120) u124 124),Z6108,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4312 u63 63) u127 127),(R Z7169 u64 64),(R u65 Z434 65)⟩,⟨(R u24 Z1218 24),Z5075,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5532,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3041,(R (R Z6312 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z568,(R Z4596 u106 106),(R (R (R Z7446 u16 16) u44 44) u80 80),Z568⟩,⟨Z1408,Z5193,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R (R Z5671 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3452,Z6546,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R (R Z6786 u16 16) u44 44) u80 80),(R u65 Z128 65)⟩,⟨Z934,Z4816,(R Z7716 u44 44),Z934⟩,⟨(R u29 Z1554 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z4074,(R (R Z6943 u16 16) u80 80),Z294⟩,⟨(R u24 Z1107 24),(R Z4972 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨Z2751,Z6158,Z2751,Z2751⟩⟩,⟨⟨Z480,(R Z4364 u126 126),(R Z7272 u44 44),Z480⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨(R u104 Z2071 104),(R Z5567 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6350,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z607,(R (R (R Z4671 u63 63) u106 106) u127 127),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z607⟩,⟨Z1425,(R Z5218 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R (R Z5716 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z6668,(R u65 Z30 65)⟩,⟨Z714,Z4735,(R Z7530 u64 64),Z714⟩,⟨(R Z1462 u124 124),Z5253,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2383 45),(R Z5757 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z179,Z3860,Z6815,Z179⟩,⟨Z991,Z4849,(R Z7765 u64 64),Z991⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5362 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,(R Z4163 u106 106),(R Z7067 u64 64),Z332⟩,⟨(R u24 Z1157 24),(R (R Z5020 u63 63) u127 127),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨(R u24 Z2853 24),Z6218,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z524,(R Z4462 u126 126),(R Z7394 u64 64),Z524⟩,⟨Z1350,(R Z5141 u106 106),Z1350,Z1350⟩,⟨Z2218,(R Z5606 u126 126),Z2218,Z2218⟩,⟨Z3327,(R Z6422 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z6726,(R u65 Z63 65)⟩,⟨Z776,Z4769,Z7582,Z776⟩,⟨(R u93 Z1490 93),(R Z5278 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2466 104),(R Z5809 u126 126),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3976,(R Z6865 u44 44),(R u65 Z221 65)⟩,⟨(R u24 Z1007 24),(R Z4894 u120 120),(R Z7818 u44 44),(R u24 Z1007 24)⟩,⟨Z1736,(R (R Z5389 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R Z6074 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4252 u63 63) u127 127),(R Z7100 u44 44),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),Z5058,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1948 u40 40),(R (R (R Z5508 u63 63) u126 126) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2962 60),Z6270,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,(R (R Z4552 u63 63) u127 127),(R (R Z7418 u16 16) u80 80),Z554⟩,⟨Z1381,(R Z5173 u106 106),Z1381,Z1381⟩,⟨Z2240,(R (R Z5646 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3395,Z6510,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z6755,(R u1 Z100 1)⟩,⟨Z920,(R (R Z4798 u63 63) u127 127),Z7620,Z920⟩,⟨(R u29 Z1506 29),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,(R Z4044 u126 126),(R Z6910 u44 44),Z281⟩,⟨Z1039,(R Z4935 u126 126),(R Z7845 u64 64),Z1039⟩,⟨(R u103 Z1809 103),Z5422,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6120,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R (R Z7193 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u24 Z1222 24),Z5083,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5538 u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4608 u120 120),(R (R Z7450 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨Z1412,Z5199,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z5691 u106 106) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3458,Z6554,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R (R Z6790 u16 16) u80 80),Z141⟩,⟨Z958,(R Z4822 u120 120),(R Z7722 u64 64),Z958⟩,⟨(R u29 Z1567 29),Z5331,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,(R Z4094 u106 106),(R Z6958 u64 64),Z298⟩,⟨Z1120,(R (R Z4978 u63 63) u127 127),Z1120,Z1120⟩,⟨(R u104 Z1850 104),Z5449,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2779,(R (R Z6174 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z491,Z4378,(R Z7291 u64 64),Z491⟩,⟨Z1323,(R Z5113 u126 126),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z5573 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3181 u64 64),Z6362,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4692 u63 63) u127 127),(R (R Z7480 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1429 60),Z5223,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,(R (R Z5724 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3506,Z6592,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35162 ok35162)
