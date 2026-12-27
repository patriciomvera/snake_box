import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135001672419377196) (lf 57349) (lf 57349)) (node (lf 103366241173668) (lf 16845766772) (lf 103366241173668) (lf 103366241173668)) (lf 6376054815) (lf 3178821)) (node (node (lf 1155085) (lf 963869282746941492) (lf 1155085) (lf 1155085)) (node (lf 4228243487) (lf 140754334695542) (lf 4228243487) (lf 4228243487)) (lf 13282196222757233557544) (lf 116561319460894)) (node (node (lf 10256777044238822162438) (lf 9298122893429356281928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 128107132035271) (lf 129750157590584) (lf 128107132035271) (lf 128107132035271)) (lf 69827109511283) (lf 1135024762163740739)) (node (node (lf 11879653513) (lf 698140415009931276) (lf 11879653513) (lf 11879653513)) (lf 120960574963860) (lf 17249042680) (lf 1117010363385823262))) (node (node (node (lf 4630585349) (lf 138550008840236) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 16845275192) (lf 66524279136309) (lf 66524279136309)) (lf 1925349) (lf 3490139)) (node (node (lf 3154370575) (lf 109963377180726) (lf 3154370575) (lf 3154370575)) (node (lf 1614019) (lf 891787500795248648) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 95661806960675)) (node (node (lf 156136825651212) (lf 1135023662652194900) (lf 156136825651212) (lf 156136825651212)) (node (lf 1679437) (lf 9076861042636729712710) (lf 1679437) (lf 1679437)) (lf 140204310323415) (lf 783720896249823262)) (node (node (lf 1417261) (lf 1062934733740933134) (lf 1417261) (lf 1417261)) (lf 1108003719927611542) (lf 3211529) (lf 810740298346299432))) (node (node (node (lf 1105927) (lf 9298059828740921819182) (lf 1105927) (lf 1105927)) (node (lf 1548443) (lf 1130533262130511942) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 3260777)) (node (node (lf 1450125) (lf 1117002666804314176) (lf 1450125) (lf 1450125)) (node (lf 8412670172895966150788) (lf 7305649325995941199894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298226494919463764140) (lf 117653516083264)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 8707854109071898132620) (lf 140754200477928) (lf 918833285130780702)) (node (node (lf 8707709974640019669132) (lf 1130531059885998102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1827037) (lf 3490077) (lf 7896161319033439420456))) (node (node (node (lf 1188972292462395396) (lf 100067638165556) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094074925) (lf 1130538761970434152) (lf 4094074925) (lf 4094074925)) (lf 16040927463) (lf 3219847)) (node (node (lf 5704687637) (lf 786496) (lf 5704687637) (lf 5704687637)) (node (lf 44535120453641) (lf 130853695766584) (lf 44535120453641) (lf 44535120453641)) (lf 7986896947) (lf 954875284275494988)) (node (node (lf 15503581319) (lf 1130517864806744072) (lf 15503581319) (lf 15503581319)) (lf 14027423944) (lf 1153060609606910140) (lf 112155286831134)) (node (node (lf 92487031301390908245950482) (lf 140754334023716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6510321741) (lf 3277107) (lf 7895990184446622285868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371846803936382615596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103366241058964) (lf 17181311131) (lf 103366241058964) (lf 103366241058964)) (lf 17114587351) (lf 3293509)) (node (node (lf 5167489029) (lf 1135006070466150452) (lf 5167489029) (lf 5167489029)) (node (lf 17114325175) (lf 96766150508552) (lf 17114325175) (lf 17114325175)) (lf 136904835899561) (lf 136352529055774)) (node (node (lf 14429642887) (lf 139651399532616) (lf 14429642887) (lf 14429642887)) (node (lf 128106595131529) (lf 17180819512) (lf 128106595131529) (lf 128106595131529)) (lf 69826975031351) (lf 786499)) (node (node (lf 128104984289445) (lf 1130517865075179532) (lf 128104984289445) (lf 128104984289445)) (lf 1761367) (lf 3219847) (lf 139646433230878))) (node (node (node (lf 2483200005) (lf 98967723868206) (lf 2483200005) (lf 2483200005)) (node (lf 35737953542185) (lf 1130512371275055172) (lf 35737953542185) (lf 35737953542185)) (lf 1892547) (lf 3408225)) (node (node (lf 95667109314694) (lf 9150539923744552026166) (lf 95667109314694) (lf 95667109314694)) (node (lf 97926681115943860034904130) (lf 9076861008551869251592) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 68726792429645) (lf 1116988373152940067)) (node (node (lf 10551960982613777367054) (lf 9372062998708729348180) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 59928551661581) (lf 1108015258625015916) (lf 59928551661581) (lf 59928551661581)) (lf 9150697582724241866934) (lf 11543085086)) (node (node (lf 11068532865973856059428) (lf 96767426330644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 5839167561) (lf 3178765) (lf 819747497601056808))) (node (node (node (lf 1543626759) (lf 9371900848231422787630) (lf 1543626759) (lf 1543626759)) (node (lf 2056383) (lf 140754334302278) (lf 2056383) (lf 2056383)) (lf 15638241477) (lf 3309933)) (node (node (lf 14027202697) (lf 1117004865827602496) (lf 14027202697) (lf 14027202697)) (node (lf 127008023060679) (lf 9076861016248450646038) (lf 127008023060679) (lf 127008023060679)) (lf 69826438324271) (lf 138546787147840)) (node (node (lf 125906229502117) (lf 1130481580922486792) (lf 125906229502117) (lf 125906229502117)) (lf 5436432399) (lf 17181909224) (lf 12080021534)) (node (node (lf 1360121175480811534) (lf 1130538756467507222) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 1810587) (lf 3473695) (lf 117659019165736))) (node (node (node (lf 1188989886728839174) (lf 918833285130879028) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8389107757) (lf 1130534364192292972) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 3473789)) (node (node (lf 117110136283283) (lf 17046683712) (lf 117110136283283) (lf 117110136283283)) (node (lf 5436416069) (lf 936857585956028486) (lf 5436416069) (lf 5436416069)) (lf 68727329415253) (lf 14227767331)) (node (node (lf 126456052383878) (lf 1130533257969762312) (lf 126456052383878) (lf 126456052383878)) (lf 16309215443) (lf 2089087) (lf 138546787123230)) (node (node (lf 12282388627) (lf 138001864065092) (lf 12282388627) (lf 12282388627)) (lf 761941) (lf 3424567) (lf 7527082324569524437036)))) (node (node (node (node (lf 1204363) (lf 116559775957036) (lf 1204363) (lf 1204363)) (node (lf 11437512784544570728498) (lf 138001997414456) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 942181) (lf 3260743)) (node (node (lf 13758472331) (lf 139650057355316) (lf 13758472331) (lf 13758472331)) (node (lf 1441187619047702584) (lf 891787497708126216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1049465172316979368) (lf 810740295393411107)) (node (node (lf 10134659209) (lf 13690994764) (lf 10134659209) (lf 10134659209)) (node (lf 8560226109437932765320) (lf 891820486144081988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905775538391) (lf 16913031292)) (node (node (lf 3154485291) (lf 140754333827084) (lf 3154485291) (lf 3154485291)) (lf 7986667543) (lf 3318163) (lf 1135043453861691422))) (node (node (node (lf 11074084997) (lf 900815587818078254) (lf 11074084997) (lf 11074084997)) (node (lf 516157) (lf 1130534361507938372) (lf 516157) (lf 516157)) (lf 1876069) (lf 3162467)) (node (node (lf 1171593) (lf 1144014369366736950) (lf 1171593) (lf 1171593)) (node (lf 112713432342661) (lf 140746884055052) (lf 112713432342661) (lf 112713432342661)) (lf 139104127639725) (lf 1135006070465912884)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 130306155323589) (lf 8121147497) (lf 900815587817930782)) (node (node (lf 130304007577765) (lf 137998642348052) (lf 130304007577765) (lf 130304007577765)) (lf 6510256201) (lf 3162383) (lf 11274813480))) (node (node (node (lf 13355786375) (lf 9371909855430677545006) (lf 13355786375) (lf 13355786375)) (node (lf 1400987) (lf 1130533262801600592) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 3277173)) (node (node (lf 14161191059) (lf 14227767360) (lf 14161191059) (lf 14161191059)) (node (lf 1035937878814244998) (lf 90167738564644) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203773452463) (lf 13422362659)) (node (node (lf 1026919682362613892) (lf 96767426232328) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 7449665551) (lf 2089211) (lf 100059853537310)) (node (node (lf 16040452239) (lf 882795697320525860) (lf 16040452239) (lf 16040452239)) (lf 1826971) (lf 3260709) (lf 1134999473396383784))) (node (node (node (lf 13490004101) (lf 12080119860) (lf 13490004101) (lf 13490004101)) (node (lf 16980091053) (lf 1130538762238869612) (lf 16980091053) (lf 16980091053)) (lf 1892551) (lf 3383707)) (node (node (lf 117110136283269) (lf 7822338331533634011208) (lf 117110136283269) (lf 117110136283269)) (node (lf 4899512329) (lf 17181311092) (lf 4899512329) (lf 4899512329)) (lf 66528305913909) (lf 1117009268907638868)) (node (node (lf 57728185999397) (lf 137997837041672) (lf 57728185999397) (lf 57728185999397)) (lf 7852433477) (lf 9445881521099734106302) (lf 13690830878)) (node (node (lf 64324987412501) (lf 138002669371472) (lf 64324987412501) (lf 64324987412501)) (lf 14832804045) (lf 3391803) (lf 7822239236948668891180)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (node (lf 16577388695) (lf 129752774836280) (lf 16577388695) (lf 16577388695)) (lf 876579) (lf 3211609)) (node (node (lf 13758734477) (lf 100062001102902) (lf 13758734477) (lf 13758734477)) (node (lf 565315) (lf 7674728314962298044424) (lf 565315) (lf 565315)) (lf 1925227) (lf 11274616867)) (node (node (lf 1269907) (lf 9150548947436481200212) (lf 1269907) (lf 1269907)) (node (lf 630859) (lf 9076861041537218084932) (lf 630859) (lf 630859)) (lf 140204444672183) (lf 819747494782369822)) (node (node (lf 11745468587) (lf 138000521609230) (lf 11745468587) (lf 11745468587)) (lf 135804116066455) (lf 3482023) (lf 774711501327269928))) (node (node (node (lf 13221601413) (lf 1116988373153087534) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751533025017898) (lf 140754334285892) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 7047258149) (lf 3309923)) (node (node (lf 14027202703) (lf 918844280247222336) (lf 14027202703) (lf 14027202703)) (node (lf 117111747289221) (lf 7305793436785970806798) (lf 117111747289221) (lf 117111747289221)) (lf 1135037413930598604) (lf 12214255651)) (node (node (lf 29140078338053) (lf 16912449632) (lf 29140078338053) (lf 29140078338053)) (lf 130305886822541) (lf 66528306077753) (lf 11677319198)) (node (node (lf 6936768500368374268044) (lf 138000521674774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1549304248285167688) (lf 3326231) (lf 9298059825442386935848))) (node (node (node (lf 1237127) (lf 139649654702126) (lf 1237127) (lf 1237127)) (node (lf 4362575925) (lf 140754334384208) (lf 4362575925) (lf 4362575925)) (lf 7047274567) (lf 3277175)) (node (node (lf 1220629) (lf 14362001472) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 9076689887159191650340) (lf 4899528773) (lf 4899528773)) (lf 139654017663150) (lf 1135017065582231619)) (node (node (lf 15503581353) (lf 882790748243132424) (lf 15503581353) (lf 15503581353)) (lf 6510223437) (lf 68727329366109) (lf 1116992771199516702)) (node (node (lf 11879686313) (lf 1062939682415673380) (lf 11879686313) (lf 11879686313)) (lf 2056395) (lf 3244331) (lf 139649252048936))) (node (node (node (lf 13490266249) (lf 109963242962996) (lf 13490266249) (lf 13490266249)) (node (lf 8523358271) (lf 140754334629998) (lf 8523358271) (lf 8523358271)) (lf 13282196222757368004680) (lf 3506559)) (node (node (lf 47830836371475) (lf 9150539933640156676168) (lf 47830836371475) (lf 47830836371475)) (node (lf 7047028745) (lf 108859436351544) (lf 7047028745) (lf 7047028745)) (lf 112434676557187077582258228) (lf 14362001475)) (node (node (lf 1333122668064743460) (lf 140746616168456) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 117112149942421) (lf 141304359002361) (lf 1117009263874179102)) (node (node (lf 64324987297813) (lf 138004548419692) (lf 64324987297813) (lf 64324987297813)) (lf 794719) (lf 3473729) (lf 954857684640202796))))) (node (node (node (node (node (lf 548869) (lf 7527172396562072010796) (lf 548869) (lf 548869)) (node (lf 103366241173652) (lf 135251742646390) (lf 103366241173652) (lf 103366241173652)) (lf 1040479) (lf 3195205)) (node (node (lf 3020005387) (lf 117659824472116) (lf 3020005387) (lf 3020005387)) (node (lf 8523341871) (lf 7231862342004387381256) (lf 8523341871) (lf 8523341871)) (lf 136904835915977) (lf 117660831105054)) (node (node (lf 12282159251) (lf 13422559304) (lf 12282159251) (lf 12282159251)) (node (lf 128106595147913) (lf 1108015258624950328) (lf 128106595147913) (lf 128106595147913)) (lf 69827109511255) (lf 1135024766928781398)) (node (node (lf 15637815465) (lf 738675560435449868) (lf 15637815465) (lf 15637815465)) (lf 117112082825364) (lf 3162371) (lf 1135024762163740702))) (node (node (node (lf 1409392645) (lf 139649520484396) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558569) (lf 138005219033144) (lf 35737953558569) (lf 35737953558569)) (lf 1990885) (lf 3539291)) (node (node (lf 9961448981879698046982) (lf 9150485880549023481910) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1630403) (lf 9076689871766028861448) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 954858784151683107)) (node (node (lf 1288081172555022350) (lf 136353669906516) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 59928820162629) (lf 9076861048134287851600) (lf 59928820162629) (lf 59928820162629)) (lf 140204310192311) (lf 819749693805658142)) (node (node (lf 59926403964941) (lf 1071941932995690510) (lf 59926403964941) (lf 59926403964941)) (lf 1108007568553853078) (lf 3260681) (lf 98967321215016))) (node (node (node (lf 1006706695) (lf 112161863598126) (lf 1006706695) (lf 1006706695)) (node (lf 2056381) (lf 1130534361642156102) (lf 2056381) (lf 2056381)) (lf 7852564517) (lf 3309929)) (node (node (lf 14027202701) (lf 1144024264971190336) (lf 14027202701) (lf 14027202701)) (node (lf 1630279) (lf 9076536757075279380502) (lf 1630279) (lf 1630279)) (lf 1135037413527748780) (lf 548928)) (node (node (lf 99517145063557) (lf 139654889193596) (lf 99517145063557) (lf 99517145063557)) (lf 8707854107422429315212) (lf 17181909238) (lf 954862082686615582)) (node (node (lf 8707709976289488437388) (lf 1071941933532561430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1810643) (lf 3522845) (lf 116559507521576))) (node (node (node (lf 1188989884648439812) (lf 9297978767246163886132) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 499765) (lf 140753058619496) (lf 499765) (lf 499765)) (lf 16577798375) (lf 3375485)) (node (node (lf 10182981059645083369476) (lf 136347495694400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7047028807) (lf 17181311032) (lf 7047028807) (lf 7047028807)) (lf 16577880243) (lf 1135019264605519939)) (node (node (lf 100067236446342) (lf 1044920334828765192) (lf 100067236446342) (lf 100067236446342)) (lf 14430150867) (lf 1153060609606779068) (lf 117653516058654)) (node (node (lf 12282405043) (lf 11812429880) (lf 12282405043) (lf 12282405043)) (lf 8389402717) (lf 3391797) (lf 95669054717996)))) (node (node (node (node (lf 1106053) (lf 7822338316140471222316) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 17181925552) (lf 1499191) (lf 1499191)) (lf 17047478486) (lf 3342661)) (node (node (lf 5167751181) (lf 1144013269855109172) (lf 5167751181) (lf 5167751181)) (node (lf 17114325167) (lf 882802293115224072) (lf 17114325167) (lf 17114325167)) (lf 136904835670185) (lf 138551552344094)) (node (node (lf 14429905047) (lf 116561923440716) (lf 14429905047) (lf 14429905047)) (node (lf 128107132035209) (lf 7674737355146901635140) (lf 128107132035209) (lf 128107132035209)) (lf 113039213253971786519593046) (lf 1597536)) (node (node (lf 128104447385737) (lf 1062934733606715404) (lf 128104447385737) (lf 128104447385737)) (lf 5839151127) (lf 3260675) (lf 16643981342))) (node (node (node (lf 4630683653) (lf 819750793988456494) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023605) (lf 1130517868833275972) (lf 66524816023605) (lf 66524816023605)) (lf 1925315) (lf 3490145)) (node (node (lf 9597722761) (lf 117659958689846) (lf 9597722761) (lf 9597722761)) (node (lf 97926681079912863791333380) (lf 140746616111112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792233005) (lf 1135002771930857507)) (node (node (lf 303139) (lf 14362083414) (lf 303139) (lf 303139)) (lf 100344827939109294114947140) (lf 9372058511608756486326) (lf 1116987273641295902)) (node (node (lf 97318390292645) (lf 1130511268542185492) (lf 97318390292645) (lf 97318390292645)) (lf 8120885333) (lf 3195149) (lf 100066832859176))) (node (node (node (lf 4764852231) (lf 963865984212058158) (lf 4764852231) (lf 4764852231)) (node (lf 1466539) (lf 1130531063778312272) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 3285391)) (node (node (lf 1712305) (lf 1135019264605519936) (lf 1712305) (lf 1712305)) (node (lf 118210990497927) (lf 96768029556772) (lf 118210990497927) (lf 118210990497927)) (lf 69826438291503) (lf 139646432993344)) (node (node (lf 810742502202318980) (lf 698140414741495816) (lf 810742502202318980) (lf 810742502202318980)) (lf 7449747527) (lf 1024123) (lf 1116991671687872542)) (node (node (lf 11142328850567594852366) (lf 140747891458070) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827027) (lf 3490079) (lf 9298122875837170237480))) (node (node (node (lf 1188989886728839172) (lf 954862082686713908) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1024061) (lf 129752774901868) (lf 1024061) (lf 1024061)) (lf 1958119) (lf 3506557)) (node (node (lf 12147925125) (lf 1135043453861691456) (lf 12147925125) (lf 12147925125)) (node (lf 57729796874309) (lf 140750777352262) (lf 57729796874309) (lf 57729796874309)) (lf 68727329415221) (lf 14227767363)) (node (node (lf 126456052433030) (lf 1071941932593037320) (lf 126456052433030) (lf 126456052433030)) (lf 14430134419) (lf 14093884496544902398014) (lf 139646432968734)) (node (node (lf 16308953267) (lf 108863463579718) (lf 16308953267) (lf 16308953267)) (lf 8389369933) (lf 3211577) (lf 810742497369554988)))) (node (node (node (node (lf 1597579) (lf 9150539918246993887276) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 138002668585016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 827459) (lf 3293511)) (node (node (lf 112711552835723) (lf 900819985864589366) (lf 112711552835723) (lf 112711552835723)) (node (lf 175926223028284) (lf 74774575775752) (lf 175926223028284) (lf 175926223028284)) (lf 9150634525732254580904) (lf 810740296400142376)) (node (node (lf 1237129) (lf 136353133035596) (lf 1237129) (lf 1237129)) (node (lf 1044945627757707400) (lf 9076689904751377694788) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775538359) (lf 17046683715)) (node (node (lf 3020251147) (lf 1130485979371716622) (lf 3020251147) (lf 3020251147)) (lf 47834326425623) (lf 3326211) (lf 1144052852273938462))) (node (node (node (lf 13221568645) (lf 954858784151830574) (lf 13221568645) (lf 13221568645)) (node (lf 516139) (lf 138001863573572) (lf 516139) (lf 516139)) (lf 7315726437) (lf 3195235)) (node (node (lf 11879440521) (lf 136351656640566) (lf 11879440521) (lf 11879440521)) (node (lf 125908377215173) (lf 9076861010750892507148) (lf 125908377215173) (lf 125908377215173)) (lf 139104127590605) (lf 900827140072210486)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 114912724033677) (lf 66528440295481) (lf 954858784151683102)) (node (node (lf 103915460010125) (lf 140754333892628) (lf 103915460010125) (lf 103915460010125)) (lf 8120967253) (lf 3277077) (lf 7527172394363048755240))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (node (lf 2056363) (lf 1130534362313244752) (lf 2056363) (lf 2056363)) (lf 1892455) (lf 3309941)) (node (node (lf 14161207443) (lf 1117009263874179136) (lf 14161207443) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 140748494667812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139654017663206) (lf 13423370312)) (node (node (lf 1026919682631049348) (lf 138000521560072) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12322920488879407054862) (lf 2056435) (lf 954863182198259742)) (node (node (lf 8781505959783715651726) (lf 891802896575283236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1728715) (lf 3309861) (lf 1144006672785342504))) (node (node (node (lf 1384585) (lf 1116991671687970868) (lf 1384585) (lf 1384585)) (node (lf 4362592311) (lf 140754334613612) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 3408255)) (node (node (lf 954862087049461892) (lf 112163608428616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57729259970569) (lf 891820483057057848) (lf 57729259970569) (lf 57729259970569)) (lf 68727329300533) (lf 1144030862041055299)) (node (node (lf 57727112224777) (lf 1107970729612066824) (lf 57727112224777) (lf 57727112224777)) (lf 5704818709) (lf 9445881521099733975230) (lf 1117004865827602462)) (node (node (lf 31339638464533) (lf 127555161251944) (lf 31339638464533) (lf 31339638464533)) (lf 16980353237) (lf 3350935) (lf 100067101294636)))) (node (node (node (node (lf 872488965) (lf 9371909854331165917228) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161174) (lf 138004547862584) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 942147) (lf 3277145)) (node (node (lf 918828891447050372) (lf 12214337590) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 581699) (lf 1153029265873731592) (lf 581699) (lf 581699)) (lf 7449976939) (lf 11274838056)) (node (node (lf 1269899) (lf 9298122900026426048596) (lf 1269899) (lf 1269899)) (node (lf 15772262603) (lf 8560226107782356140102) (lf 15772262603) (lf 15772262603)) (lf 136905775440087) (lf 92363272028190)) (node (node (lf 11611234443) (lf 85221681070094) (lf 11611234443) (lf 11611234443)) (lf 1108007568553951430) (lf 3514795) (lf 783718700582027304))) (node (node (node (lf 11074183301) (lf 1135002771931004974) (lf 11074183301) (lf 11074183301)) (node (lf 1564861) (lf 1130517868967493702) (lf 1564861) (lf 1564861)) (lf 7852630117) (lf 3342691)) (node (node (lf 1155209) (lf 954873077803057216) (lf 1155209) (lf 1155209)) (node (lf 8412670172896167502018) (lf 9076861011850404134926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413930598572) (lf 112155286855744)) (node (node (lf 55528894341157) (lf 17046683744) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898132676) (lf 8121131065) (lf 1135002771930857502)) (node (node (lf 8707709976289488486564) (lf 1130511268676403222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1549304248956256328) (lf 3375389) (lf 7822338313941447966760))) (node (node (node (lf 13355901063) (lf 819754092523339828) (lf 13355901063) (lf 13355901063)) (node (lf 4362575917) (lf 1130533264412213352) (lf 4362575917) (lf 4362575917)) (lf 7986864231) (lf 3342711)) (node (node (lf 3556941843) (lf 1117010363385823296) (lf 3556941843) (lf 3556941843)) (node (lf 57729259987013) (lf 1153030367264423972) (lf 57729259987013) (lf 57729259987013)) (lf 139654017630382) (lf 1144024264971190339)) (node (node (lf 15503646889) (lf 1130511267736879112) (lf 15503646889) (lf 15503646889)) (lf 6510223433) (lf 14020088513050675216444) (lf 1135007169977434142)) (node (node (lf 97318457409704) (lf 1071946881670430756) (lf 97318457409704) (lf 97318457409704)) (lf 1663131) (lf 3391789) (lf 9298275998224501112872))) (node (node (node (lf 1006739467) (lf 9150485879449511854132) (lf 1006739467) (lf 1006739467)) (node (lf 4228309039) (lf 138005219033204) (lf 4228309039) (lf 4228309039)) (lf 13282128667113555558440) (lf 3539327)) (node (node (lf 30238650327047) (lf 9298113886230101524552) (lf 30238650327047) (lf 30238650327047)) (node (lf 114912455614661) (lf 140750776483896) (lf 114912455614661) (lf 114912455614661)) (lf 112434528969722038816768052) (lf 14362894422)) (node (node (lf 11879653541) (lf 140754333794312) (lf 11879653541) (lf 11879653541)) (lf 121510330671253) (lf 141304291885304) (lf 1135023662652096542)) (node (node (lf 93089501971846011145191444) (lf 130853696135278) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8523620447) (lf 3506497) (lf 963864884029161516))))) (node (node (node (node (node (lf 548871) (lf 109962706092076) (lf 548871) (lf 548871)) (node (lf 99517749035156) (lf 135251742384246) (lf 99517749035156) (lf 99517749035156)) (lf 778271) (lf 3227973)) (node (node (lf 5167489035) (lf 12080382004) (lf 5167489035) (lf 5167489035)) (node (lf 8523341855) (lf 7305649318299359805448) (lf 8523341855) (lf 8523341855)) (lf 136904835915945) (lf 548894)) (node (node (lf 14429642899) (lf 136352864600136) (lf 14429642899) (lf 14429642899)) (node (lf 128107132035269) (lf 140753326932024) (lf 128107132035269) (lf 128107132035269)) (lf 69827109511223) (lf 1144031961552699459)) (node (node (lf 15637749897) (lf 96767426265100) (lf 15637749897) (lf 15637749897)) (lf 990909030104334484) (lf 3187075) (lf 1144031961552699422))) (node (node (node (lf 2483134469) (lf 9298276000423524368428) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023607) (lf 17181139000) (lf 66524816023607) (lf 66524816023607)) (lf 1876163) (lf 3318163)) (node (node (lf 11745222795) (lf 112162400469046) (lf 11745222795) (lf 11745222795)) (node (lf 1728707) (lf 1153030365385375752) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 95663954444323)) (node (node (lf 1288081174635470870) (lf 138552693194836) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535388872717) (lf 9076861061328427384936) (lf 44535388872717) (lf 44535388872717)) (lf 9372063017957968363734) (lf 918828887084204062)) (node (node (lf 59926403915789) (lf 1130534357884059662) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 3293449) (lf 9297969753449839362088))) (node (node (node (lf 1543577607) (lf 9298077843139431333934) (lf 1543577607) (lf 1543577607)) (node (lf 1564851) (lf 1130538759688732742) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 3195245)) (node (node (lf 1450121) (lf 954875276826345536) (lf 1450121) (lf 1450121)) (node (lf 5839069255) (lf 140747555143702) (lf 5839069255) (lf 5839069255)) (lf 1957999) (lf 1597504)) (node (node (lf 125906229469349) (lf 1130480481410842632) (lf 125906229469349) (lf 125906229469349)) (lf 8707854109071898083468) (lf 16712122600) (lf 963869282075574302)) (node (node (lf 1433647) (lf 1130534358420930582) (lf 1433647) (lf 1433647)) (lf 1810635) (lf 3359007) (lf 9298113868637915480104))) (node (node (node (lf 9740205152082650513412) (lf 9371765743541136310324) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8389107765) (lf 140754334580840) (lf 8389107765) (lf 8389107765)) (lf 15638257863) (lf 3391869)) (node (node (lf 12147925139) (lf 16643981376) (lf 12147925139) (lf 12147925139)) (node (lf 4899528713) (lf 891820490170613828) (lf 4899528713) (lf 4899528713)) (lf 16309182643) (lf 963886874261880899)) (node (node (lf 126456052433064) (lf 1130531058946473992) (lf 126456052433064) (lf 126456052433064)) (lf 16309199059) (lf 9445872513899808129212) (lf 524318)) (node (node (lf 12148170899) (lf 16845766712) (lf 12148170899) (lf 12148170899)) (lf 794717) (lf 3424565) (lf 9297942734051098345516)))) (node (node (node (node (lf 1597573) (lf 112161729380396) (lf 1597573) (lf 1597573)) (node (lf 65424767508503) (lf 138001863180344) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348688) (lf 3162439)) (node (node (lf 9887797121270128132100) (lf 136351522422836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1441187619047702584) (lf 140749300629512) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117020816129425608) (lf 139651063988254)) (node (node (lf 963870385950048390) (lf 9150539935839179931724) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1044949476249747652) (lf 8560181070686570725444) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 113038991888536552793096246) (lf 16643981379)) (node (node (lf 128104984289417) (lf 1130534357749841932) (lf 128104984289417) (lf 128104984289417)) (lf 7986667591) (lf 3285391) (lf 16912449566))) (node (node (node (lf 4630814725) (lf 7822239238048180518958) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023593) (lf 1130531062973005892) (lf 66524816023593) (lf 66524816023593)) (lf 1990851) (lf 3514795)) (node (node (lf 1171597) (lf 12214599734) (lf 1171597) (lf 1171597)) (node (lf 97926681115941660810297348) (lf 738667308461096972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13429720636300764741676) (lf 819754092724666420)) (node (node (lf 352291) (lf 1144031961552781398) (lf 352291) (lf 352291)) (lf 130305886871749) (lf 2039929) (lf 819750793317302302)) (node (node (lf 103915728511141) (lf 1130531059751780372) (lf 103915728511141) (lf 103915728511141)) (lf 6510272585) (lf 3244301) (lf 9297978760649094119464))) (node (node (node (lf 4764917767) (lf 117659421818926) (lf 4764917767) (lf 4764917767)) (node (lf 1466523) (lf 1062963871671484496) (lf 1466523) (lf 1466523)) (lf 15906676933) (lf 3482023)) (node (node (lf 936845489046913160) (lf 1144026463994478656) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1035945575462789314) (lf 882795691481956388) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8523735087) (lf 918844288233209928)) (node (node (lf 1026919682631073957) (lf 1130485978969063432) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5436399631) (lf 1040507) (lf 1135006070465789982)) (node (node (lf 11879702671) (lf 96768030367780) (lf 11879702671) (lf 11879702671)) (lf 1827019) (lf 3522847) (lf 11275075624))) (node (node (node (lf 1122439) (lf 963869282075672628) (lf 1122439) (lf 1122439)) (node (lf 12685058221) (lf 138004547928172) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 3539325)) (node (node (lf 14295408773) (lf 1144050653250650176) (lf 14295408773) (lf 14295408773)) (node (lf 44535120437257) (lf 1108015262517346412) (lf 44535120437257) (lf 44535120437257)) (lf 68727597867093) (lf 14228676692)) (node (node (lf 1384489) (lf 1130534357481406472) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 14093884496544365527102) (lf 13422362654)) (node (node (lf 1089971177462849682) (lf 138001998282822) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 761933) (lf 3277113) (lf 98967589650476)))) (node (node (node (node (lf 1597587) (lf 9298113870836938735660) (lf 1597587) (lf 1597587)) (node (lf 16577388723) (lf 127553751547960) (lf 16577388723) (lf 16577388723)) (lf 827427) (lf 3391821)) (node (node (lf 11610988677) (lf 954863182198341686) (lf 11610988677) (lf 11610988677)) (node (lf 175926223028280) (lf 140746615619592) (lf 175926223028280) (lf 175926223028280)) (lf 1117020816129196200) (lf 819747494782369827)) (node (node (lf 1220745) (lf 139651667968076) (lf 1220745) (lf 1220745)) (node (lf 1044949476249747592) (lf 1153030369411907652) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140204444672231) (lf 1144050653250650179)) (node (node (lf 7181017131) (lf 738675560569667598) (lf 7181017131) (lf 7181017131)) (lf 65426780905495) (lf 3350935) (lf 7527046293573482151976))) (node (node (node (lf 10000375941) (lf 963865983540789294) (lf 10000375941) (lf 10000375941)) (node (lf 1007679) (lf 1130538759554515012) (lf 1007679) (lf 1007679)) (lf 7852597349) (lf 3228003)) (node (node (lf 14026924169) (lf 138550679928886) (lf 14026924169) (lf 14026924169)) (node (lf 117111478853765) (lf 96766553161742) (lf 117111478853765) (lf 117111478853765)) (lf 139104127590573) (lf 954863182198366262)) (node (node (lf 29139809902597) (lf 9372062999808240975958) (lf 29139809902597) (lf 29139809902597)) (lf 130306155323533) (lf 8121147449) (lf 963865983540641822)) (node (node (lf 130304812884133) (lf 738675561106538518) (lf 130304812884133) (lf 130304812884133)) (lf 8120967241) (lf 3211543) (lf 7822320299542938452008))) (node (node (node (lf 1171591) (lf 136351119769646) (lf 1171591) (lf 1171591)) (node (lf 9224227824150015983770) (lf 138002668879952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 3342709)) (node (node (lf 14161436819) (lf 1135023662652096576) (lf 14161436819) (lf 14161436819)) (node (lf 1035945575395639430) (lf 7305793448880598712356) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144045712696983726) (lf 1117002666804314179)) (node (node (lf 12282355881) (lf 85221278416904) (lf 12282355881) (lf 12282355881)) (lf 12322920488879004368910) (lf 2056427) (lf 100062001020958)) (node (node (lf 11879702701) (lf 1130512369127571492) (lf 11879702701) (lf 11879702701)) (lf 2056403) (lf 3326245) (lf 136350717116456))) (node (node (node (lf 1646729) (lf 1135006070465888308) (lf 1646729) (lf 1646729)) (node (lf 4362592303) (lf 138004682145902) (lf 4362592303) (lf 4362592303)) (lf 57731139051561) (lf 3441023)) (node (node (lf 1237015) (lf 7896161336625625464904) (lf 1237015) (lf 1237015)) (node (lf 7047094345) (lf 107759924707384) (lf 7047094345) (lf 7047094345)) (lf 68727329169461) (lf 117660831187030)) (node (node (lf 57728185999369) (lf 1130538755527983112) (lf 57728185999369) (lf 57728185999369)) (lf 7852433429) (lf 9445881521099197104318) (lf 963886874261880862)) (node (node (lf 64325255864357) (lf 138004279984232) (lf 64325255864357) (lf 64325255864357)) (lf 16980353229) (lf 3375425) (lf 9297978762848117375020)))) (node (node (node (node (lf 1409359877) (lf 11543511084) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558581) (lf 130852286480440) (lf 35737953558581) (lf 35737953558581)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 1171471) (lf 1116992771199598646) (lf 1171471) (lf 1171471)) (node (lf 614467) (lf 7674737322161552801800) (lf 614467) (lf 614467)) (lf 16040960235) (lf 918841537910636588)) (node (node (lf 156136825323532) (lf 9371909876321398472788) (lf 156136825323532) (lf 156136825323532)) (node (lf 13758980235) (lf 1153035867104346182) (lf 13758980235) (lf 13758980235)) (lf 136905775308983) (lf 11274616862)) (node (node (lf 11745452171) (lf 1130511268139532302) (lf 11745452171) (lf 11745452171)) (lf 999917328870719638) (lf 3547567) (lf 7379508369780556333096))) (node (node (node (lf 13221666949) (lf 1144009971319963694) (lf 13221666949) (lf 13221666949)) (node (lf 1548467) (lf 1130531063107223622) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 3178857)) (node (node (lf 11879424137) (lf 963880277192015936) (lf 11879424137) (lf 11879424137)) (node (lf 8412634141899923931268) (lf 738671706507608084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1067481769849749676) (lf 116553870237760)) (node (node (lf 88255274378863047984037892) (lf 1144052852273938528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8117504253868195217548) (lf 8121032761) (lf 1144009971319816222)) (node (node (lf 8707655931444491223180) (lf 1130512368188047382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 778333) (lf 3391773) (lf 112161460944936))) (node (node (node (lf 1630343) (lf 7379517383576880857140) (lf 1630343) (lf 1630343)) (node (lf 532541) (lf 1130534363923857512) (lf 532541) (lf 532541)) (lf 7449927751) (lf 3449251)) (node (node (lf 5704425491) (lf 1135024762163740736) (lf 5704425491) (lf 5704425491)) (node (lf 40136939708425) (lf 9076861023945032040484) (lf 40136939708425) (lf 40136939708425)) (lf 1990771) (lf 1144024269602144328)) (node (node (lf 12282355847) (lf 891797947497889800) (lf 12282355847) (lf 12282355847)) (lf 53331750395977) (lf 14020088513050138345532) (lf 1144014369366392862)) (node (node (lf 1466419) (lf 90170356301860) (lf 1466419) (lf 1466419)) (lf 9224371956932425629850) (lf 3457325) (lf 9372062974519473537064))) (node (node (node (lf 9597722763) (lf 112162266251316) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 17180876916) (lf 4228309023) (lf 4228309023)) (lf 108807751456828358694338600) (lf 95660598911006)) (node (node (lf 47830836371463) (lf 117661166649416) (lf 47830836371463) (lf 47830836371463)) (node (lf 128106595147973) (lf 114356994572344) (lf 128106595147973) (lf 128106595147973)) (lf 112434676557187076642734132) (lf 1117010363385823299)) (node (node (lf 11342749833) (lf 1130481581190922252) (lf 11342749833) (lf 11342749833)) (lf 120960574963908) (lf 17249059068) (lf 1144030862041055262)) (node (node (lf 93091568025198314593337364) (lf 138004682637422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338079) (lf 3522881) (lf 11543248940))))) (node (node (node (node (node (lf 548883) (lf 9150485875051465343020) (lf 548883) (lf 548883)) (node (lf 846776247694688404) (lf 138005219508342) (lf 846776247694688404) (lf 846776247694688404)) (lf 8523603999) (lf 3260741)) (node (node (lf 3020005381) (lf 1116991671688233012) (lf 3020005381) (lf 3020005381)) (node (lf 12819292335) (lf 1153011673687425032) (lf 12819292335) (lf 12819292335)) (lf 136904835899593) (lf 1597470)) (node (node (lf 12282159239) (lf 138551887888456) (lf 12282159239) (lf 12282159239)) (node (lf 114912455598217) (lf 140753461166136) (lf 114912455598217) (lf 114912455598217)) (lf 69826975260727) (lf 786467)) (node (node (lf 97318121808009) (lf 85221546852364) (lf 97318121808009) (lf 97318121808009)) (lf 120960574849172) (lf 3195139) (lf 786462))) (node (node (node (lf 4630618117) (lf 810743596881182766) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136297) (lf 17181925432) (lf 66524279136297) (lf 66524279136297)) (lf 1925351) (lf 3375457)) (node (node (lf 11745222791) (lf 116560447045686) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 1153035862943596552) (lf 1613893) (lf 1613893)) (lf 68726792478797) (lf 11677319203)) (node (node (lf 1288081174635470862) (lf 139652204838996) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 59928820162573) (lf 9076870070726705397868) (lf 59928820162573) (lf 59928820162573)) (lf 9372063017957968363702) (lf 963864884028997662)) (node (node (lf 11068316684945203691532) (lf 137998239694862) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6510272597) (lf 3326217) (lf 9371756729744811786280))) (node (node (node (lf 4764803079) (lf 116559910174766) (lf 4764803079) (lf 4764803079)) (node (lf 1564827) (lf 140750776918086) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3244397)) (node (node (lf 1712265) (lf 13690830912) (lf 1712265) (lf 1712265)) (node (lf 98531217821732469624815622) (lf 7674728322658879438870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735147) (lf 136347495456832)) (node (node (lf 99517413499013) (lf 698136016694919176) (lf 99517413499013) (lf 99517413499013)) (lf 7449747531) (lf 140754200477928) (lf 98962489376798)) (node (node (lf 61026049810447) (lf 137998776565782) (lf 61026049810447) (lf 61026049810447)) (lf 2056413) (lf 3408159) (lf 9371900844932887904296))) (node (node (node (lf 9740205152082650513412) (lf 900818886352961588) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 499757) (lf 1071986464089030764) (lf 499757) (lf 499757)) (lf 1908967) (lf 3416479)) (node (node (lf 14295408787) (lf 16912449600) (lf 14295408787) (lf 14295408787)) (node (lf 57729259986953) (lf 936856486444400708) (lf 57729259986953) (lf 57729259986953)) (lf 1126035163082014898) (lf 963886881576763476)) (node (node (lf 126455515512966) (lf 1062934733338279944) (lf 126455515512966) (lf 126455515512966)) (lf 14295916691) (lf 1139548160517701820) (lf 136347495432222)) (node (node (lf 16308936883) (lf 107763951951940) (lf 16308936883) (lf 16308936883)) (lf 8389369941) (lf 3359031) (lf 810742495222071340)))) (node (node (node (node (lf 1597575) (lf 9150503889449974857772) (lf 1597575) (lf 1597575)) (node (lf 65424633258007) (lf 108862053597240) (lf 65424633258007) (lf 65424633258007)) (lf 843877) (lf 3211591)) (node (node (lf 11610988683) (lf 138550545711156) (lf 11610988683) (lf 11610988683)) (node (lf 1441187619047702584) (lf 882780298319167496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117020816129425576) (lf 783718697226534947)) (node (node (lf 1237141) (lf 117661435084876) (lf 1237141) (lf 1237141)) (node (lf 936859236700815496) (lf 8781541999571487998020) (lf 936859236700815496) (lf 936859236700815496)) (lf 140204444672243) (lf 16912449603)) (node (node (lf 1044931881915941000) (lf 137998105477132) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5839052823) (lf 3293443) (lf 17046683678))) (node (node (node (lf 10000343173) (lf 100067235512366) (lf 10000343173) (lf 10000343173)) (node (lf 11511308765289750364200) (lf 1130533261996294212) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1089999768121016514) (lf 3539297)) (node (node (lf 11879440525) (lf 1116992771199860790) (lf 11879440525) (lf 11879440525)) (node (lf 117111747322053) (lf 76973599031308) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639757) (lf 98960543318068)) (node (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (lf 112713566560397) (lf 8121147509) (lf 95661806960670)) (node (node (lf 97318390243469) (lf 1130533258775068692) (lf 97318390243469) (lf 97318390243469)) (lf 8120967255) (lf 3293453) (lf 92365419708456))) (node (node (node (lf 1122439) (lf 9298122879135705120814) (lf 1122439) (lf 1122439)) (node (lf 2056371) (lf 1062963869524000848) (lf 2056371) (lf 2056371)) (lf 15906676901) (lf 3195253)) (node (node (lf 1543675923) (lf 963886874261880896) (lf 1543675923) (lf 1543675923)) (node (lf 963880284776317062) (lf 891802890870915108) (lf 963880284776317062) (lf 963880284776317062)) (lf 140203773485231) (lf 954873077803057219)) (node (node (lf 1026915284316102788) (lf 738675560167014408) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7449747471) (lf 2072827) (lf 1144013269854748702)) (node (node (lf 16040468655) (lf 90170355810340) (lf 16040468655) (lf 16040468655)) (lf 2056415) (lf 3195173) (lf 1116985074618466344))) (node (node (node (lf 1122437) (lf 98962489475124) (lf 1122437) (lf 1122437)) (node (lf 16980091061) (lf 1108015261108060268) (lf 16980091061) (lf 16980091061)) (lf 2023655) (lf 3359103)) (node (node (lf 14295670933) (lf 1144052852273938496) (lf 14295670933) (lf 14295670933)) (node (lf 7047028805) (lf 140753461706862) (lf 7047028805) (lf 7047028805)) (lf 68727597867061) (lf 1117009263874179139)) (node (node (lf 31338833158153) (lf 85221278908424) (lf 31338833158153) (lf 31338833158153)) (lf 5704933397) (lf 141304358953199) (lf 1117002666804314142)) (node (node (lf 1482805) (lf 114361021718608) (lf 1482805) (lf 1482805)) (lf 1024093) (lf 3359035) (lf 7379517379178834346028)))) (node (node (node (node (lf 873778601320824964) (lf 9371900847131911159852) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16577454263) (lf 138004279394360) (lf 16577454263) (lf 16577454263)) (lf 843843) (lf 3457359)) (node (node (lf 13758472325) (lf 963870381587300406) (lf 13758472325) (lf 13758472325)) (node (lf 175926223011896) (lf 7305793433487435923464) (lf 175926223011896) (lf 175926223011896)) (lf 1117020815994978472) (lf 900827139132686376)) (node (node (lf 10067542152) (lf 117661971955796) (lf 10067542152) (lf 10067542152)) (node (lf 1044949476249731208) (lf 8560226106682844512324) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204444672215) (lf 783718697226534942)) (node (node (lf 90068884478223274941366282) (lf 96767426281486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 135804653068487) (lf 3416479) (lf 7822194198753371848744))) (node (node (node (lf 11074117765) (lf 11677466670) (lf 11074117765) (lf 11074117765)) (node (lf 1007667) (lf 140750642700356) (lf 1007667) (lf 1007667)) (lf 7047258181) (lf 3260771)) (node (node (lf 1450127) (lf 9298276005921082507318) (lf 1450127) (lf 1450127)) (node (lf 125908377247941) (lf 140747018272782) (lf 125908377247941) (lf 125908377247941)) (lf 139104127393965) (lf 954870335600754742)) (node (node (lf 55528894308389) (lf 16643981408) (lf 55528894308389) (lf 55528894308389)) (lf 130306960629957) (lf 8121131113) (lf 95663954444318)) (node (node (lf 130303739076749) (lf 96767426347030) (lf 130303739076749) (lf 130303739076749)) (lf 12691900407449786155080) (lf 3277079) (lf 109962437656616))) (node (node (node (lf 13355835527) (lf 138550143057966) (lf 13355835527) (lf 13355835527)) (node (lf 1548349) (lf 1130538760359821392) (lf 1548349) (lf 1548349)) (lf 7986815079) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 1144030862041055296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 1153029267752779812) (lf 1646665) (lf 1646665)) (lf 131407344877742) (lf 1117002671837872200)) (node (node (lf 11745435783) (lf 137997836550152) (lf 11745435783) (lf 11745435783)) (lf 1712209) (lf 2072701) (lf 12214255646)) (node (node (lf 11879702697) (lf 1044925283906158628) (lf 11879702697) (lf 11879702697)) (lf 1728667) (lf 3457321) (lf 138549740404776))) (node (node (node (lf 13490266249) (lf 1144013269854847028) (lf 13490266249) (lf 13490266249)) (node (lf 4362592287) (lf 1130538762373087342) (lf 4362592287) (lf 4362592287)) (lf 66527500509225) (lf 3473791)) (node (node (lf 30238650327059) (lf 116561655005256) (lf 30238650327059) (lf 30238650327059)) (node (lf 5436416009) (lf 140750642249784) (lf 5436416009) (lf 5436416009)) (lf 112434676557187077582389332) (lf 14362001443)) (node (node (lf 1333096278779002888) (lf 140747891343368) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 64327135043605) (lf 9408965512754617893054) (lf 14227767326)) (node (node (lf 64325255864341) (lf 129754184507500) (lf 64325255864341) (lf 64325255864341)) (lf 6510338135) (lf 3408193) (lf 900814488306450476)))) (node (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (node (lf 31339772813353) (lf 138004682096696) (lf 31339772813353) (lf 31339772813353)) (lf 1892581) (lf 3391835)) (node (node (lf 25840603750407) (lf 1144014369366474806) (lf 25840603750407) (lf 25840603750407)) (node (lf 680003) (lf 8560181037701221892104) (lf 680003) (lf 680003)) (lf 16040943819) (lf 819750793317302307)) (node (node (lf 156136825651220) (lf 14227865684) (lf 156136825651220) (lf 156136825651220)) (node (lf 15772246155) (lf 1153049061244076102) (lf 15772246155) (lf 15772246155)) (lf 140204310421719) (lf 1116985074618007582)) (node (node (lf 15772016811) (lf 1130517865209397262) (lf 15772016811) (lf 15772016811)) (lf 1108007568553951382) (lf 3178761) (lf 7822230227550390878248))) (node (node (node (lf 13221798021) (lf 109962840309806) (lf 13221798021) (lf 13221798021)) (node (lf 1548459) (lf 1062958374113345606) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 3211625)) (node (node (lf 14026907785) (lf 13422362688) (lf 14026907785) (lf 14026907785)) (node (lf 8412670170696942895236) (lf 140747420925972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135037413930401964) (lf 116561319460928)) (node (node (lf 88255274414891845003001860) (lf 138555109113976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8707800064226900869260) (lf 141303956300009) (lf 819754091852234782)) (node (node (lf 8707709976289488486540) (lf 1130517865746268182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12765696389844770111562) (lf 3440925) (lf 9298077839840896450600))) (node (node (node (lf 1122313) (lf 819754094670823476) (lf 1122313) (lf 1122313)) (node (lf 8389140541) (lf 138004279492712) (lf 8389140541) (lf 8389140541)) (lf 7986798663) (lf 3187075)) (node (node (lf 3556941829) (lf 1144031961552699456) (lf 3556941829) (lf 3556941829)) (node (lf 5436416071) (lf 108863462883384) (lf 5436416071) (lf 5436416071)) (lf 7986913395) (lf 954875276826345507)) (node (node (lf 15503646895) (lf 1130512367248523272) (lf 15503646895) (lf 15503646895)) (lf 14027432137) (lf 1153060609606910172) (lf 109955995140126)) (node (node (lf 3691421747) (lf 1107975678689460260) (lf 3691421747) (lf 3691421747)) (lf 6510321749) (lf 3457327) (lf 9372080988917983051816))) (node (node (node (lf 7453250302387237781643) (lf 116560312827956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8523341879) (lf 17181925492) (lf 8523341879) (lf 8523341879)) (lf 13282196222757367775272) (lf 4496818206)) (node (node (lf 47832447049751) (lf 9150548940839411433544) (lf 47832447049751) (lf 47832447049751)) (node (lf 110514274869385) (lf 140751447654456) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 1117010368419266646)) (node (node (lf 15637749925) (lf 1130484879725854732) (lf 15637749925) (lf 15637749925)) (lf 990909030104334484) (lf 17249059064) (lf 14362001438)) (node (node (lf 846776247694688404) (lf 11812429940) (lf 846776247694688404) (lf 846776247694688404)) (lf 8523604055) (lf 3547567) (lf 1116987273641459756))))))
set_option maxRecDepth 524288 in
private def p20112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6c163456b8a9a15aa24bc54b092d156e2a5855a8abb152c2ae456d8a9a15b22e6c5ff0b99170e2ff85c28bb318b42ec45f38c5a18aa2c9c5f30b25169e2f985a68b1f18942c746138c4a184a2d7c6250b5d175e32685d68b17199c2c542398cce08e230ac6670c29178633885e08bcf19c42f341e18c960782310c64b0cb1065e32b81968b5719842d545838cbe160a20ec63b0839187e31c841c8c3b18dc20e45f18c6a10721dfc623077d178630e83be8bb318841df458b8c3e0efa11cc5f1047107862f081e0832f17640cb40098b1600222c1c5830011163e2c780088b27164c004421785ca085a104c2a3041110fe2a98bc6804b10fc01245658a9e15925d4c40517512ec60b88bb085770a8415d4b9788ce2e5a06bc11901ad139e2a984e68ae715442b945758aa215d2160c2a10581128e2aa84a28ac3153c2b0455f8a9e157a169c2a305a5159e2a7856689b709ac26d42bd85420af25bdc05916f52fce2368bf2972301545c84bab85122eaa0b5c05d02d52e261508b8896ab0fd45aa433386660af2605c0170852059a0e1c04f030207340b341bd837a08fc0e14c098a3a15122dfc2ff16f90eee5de85bf07752f361778bcc980f01445be4c0588d22df25efc44d17bd2d1e1438b468c6710245cc45b98c6616e2601c64308f12dee10c8b7a980301745be4bcd853210dc5e64bff8042019a5fec6430b4b18942d2800097c72d44146437b85362f8a0e5c37b03950ab614c82ac97f700740334bf980ae2dca5fbc49d0ade134a5fac05d16e10b4615182d097e70a8c02d839905a52fc61f8838085a30b5c1684b9d87f62e725f7c18d09211916330864497db061424845b18cbe16c25f5c011015117be33885ef04712fa606783730056038a1c3c44700d10e0e1c183c3070d2f9e28e83a0857f0a8415f4be58842135a5f1c38f058d03ce01a80f297bf0a8401c8bde97c3033c0804b91839a2e42301c6030cc216840334bdf86720af25eec6610c062ef25edc4d30cb7143c2174217808e2f5210ac215042e0952319c5f30cb518263308633083916460108371177a13dc2c8860880d7004404d4069893a12f2000c069000201aa5eccb4f0b8d2efe5df860297af00845de4bd58536117c1c682c697a7073c5c84bd1807a045a5dec29908820dc415643a385460bfc5de43a187420f2c1d14b7980ba2de25e7c363073d2f361b982ac872b117c1ca82c6979717a4023864300ce2f2631285a4976304ac5d842cd85460b322dbc64b0b6d082602b82d08287050c0788205841208f41024b6b8a9a0fec142856b167b2cc4092467580ba2daa261c037029512fe2618421097d19a633485dd8c9a177232ec4ef09e223522f4c45908f9054e228815283970de41ee413d8396153459e4025825600940d2813c8427084c33a865d0bd11496293852504320e725e3c36509cd193e330864e8337066c00b45d18ba219463258650978b078c12a4bc3848209440dc4bc188d610ba5dfc6610b411836032860d0cbe167a5dec033057d2eee230848e85570a641554bb98cbe18325dbc3c907b60cf25dac12b02792ece14c843705d60aaa5d8c1f3087200a409f4baf886e0bbc23e4bad87e20abc19e4bab8aa21024291857297530a0405081268c3709d430d4ba784d212ac2ae4ba5881a0a4c5d1c62b0c5a17ea5d0c54f07e6159a2c4c375023d15961fa85648ac7153c2b14587801216242c342d580b60b525cfc5510a1e15cc1e584e6973b10342b68b9b8cde189a16ac2a3073211b416a4b99851615da15dc44905752e5e225817f09212e5621c813c97270c0424a4b9188ce060c0b34b8f83d609525c6c3f10681186e12f82928bd7173c2f5458d8b1a186c1dc4b8b8546042c16a45778aa215da2f6c64b0bd92696150803f002d194e17e85d48b23164432949a3934a268c1ee4b8988a200fc15e4b878c4a18222e7c6610b9d2e1618085d588ca2df22cac5950ba901fe08d807e9707192c30d42cf85460b3a5bec2a305a12de61518b7c8b8b2de42e24b81898a074a5bfc5990b912df623882d096f711bc0b44b798ce2189a5bbc0e701da005a5bac3f106fd2dce15182d496cf2d9c20640d589ca03540f64b71854611c416a416b88e205aa2d6c6570b5916ce32585b296df153c2b24b6d8cc2180a5b5c47102d1191e32386570c09185e5a786288b33166430b45db8cce176a5b4c62708192d9e33286288bcb0ee42dfc6030cc218622dec5e50cba16fa2cbc5970b7a047a2b8c5510ae12d9630186610c7d2d8e13c82831061125e27782650ab5125624a841f092d2d8620f842109a52d7e14b866a96bb02042528b5696b719bc3314b598cca2d4e1318b5296af06640df4b558a9e09c425b856689b7152c26d4b538a960fbc277855a96a317dc5a7c6670b792d365a0828e9697050413681b88bc7199c2f14b4981b20e025a3c1e3168b0664136825496870fbc08f4b418cca17da26dc3ef0ab5136626c842709b52cfe2fa828e8c6319ec2fec28f0b3b16742fe45858b0a18c420e4b3d8ada19dc2efc64d0bbd2cee1b183808ccb199c3324b398526049c59bc5f5166b19c42e24b33824e2cc633c85cb8c5a172a337c6710cdd170613681ba8b3719bc33885f4852f166c2e0429587f21032118c29704620a52597c3e504ba047a596c3fd04ee0492595c3591225) (ReplayFast.packedGroup 6 0x15b25fdc44f029d2fae06c8202970302745c04be5889e05322f2c3fb0bc917fe1f585fe979b12942b3450387fe140a5e5c2790ad52efe13284f50ab52dfe04a8b7e971706640ea828b03a52dfe04780169667078c10145eb880e17aa594c28f16821572195c31906552c960778380964711ac0b240d786ce035a281c5030ad504a620280a102512c860dc844f02a12c6613583ef094a1572581c36307392bb602a801695bb02640df435396fe0d4a334c66903512b261428b330ad52aee23682cc956713342b64aa98ce6199424b4a71849606ea537c3e709da156a31acb5b0ab518ae284856a8bd709fc2f2c5050ad5108607a84ff04350c0e225814c85a30dcc01585e50559030e2258031029d02e6181862a81670bb40fa85ea80af2c0c05c82d100ae29c421080b315522acc03340b98172030c5378635186a2c82068c0d1002d29be16b8a71084202cc5548abb00ce015e02b8a6f01662b245544abb80ae29bc0598aa915762b2600f8ac895772c0c02b8a6f15762b260bf8adc957716842e7842116512ace2d085cf165129c605c805708c2030c0598aa9008201140238ac9164207445c5816a8bd3014c5f5810c80af015c168cadd14de05ec5764057964a015c59080b3155210841738b03000210e421085e880af02e423480c300ae0b440598aa9084229c42d2c5a50ba529c60598aa9003e10846194a6f81860b0405c463580ae3012250c01d17f62efc5e6437786ee2f2a210c0c3017205b4160c0550c69076e00e82f1184506b62fa8292835711445fe40c381862bb20b3c451007e0b02061c0c30172073c2358be50172073c235816d02ce002c0b2816d01662aa405c8a7114de2c0c0b78add029e05440d681ab03c6095414484d8818702e40e7846b157610845928bd30306002c02e805902ca2c8455984d709b21284144821b047a078c0a881db0382030c1a68b2295672f9405c4421817211ac55d80b31552108455982d705ce30045904ab381662aa40218c3115662c6456e801f00cd2c660598aa902f606bc01b814f08a22ffc58c44218172073c2358a7114de30ec56e817b02ce059400584d909ae0a2421084a1029e05440d68bc4987702cc554801f0b42173c619cb0316530bb459445e99792190c0598aa905ce14f42f44c318036010c0324bfd807e0afa5c2c59f164f2ee41bd40b981722c940598aa905f22c9a199c2fb06652c9e05c8b2501662aa45948435164e11545c28bfd08f502e605c8aec983f1124182833380720cca32cc17f183d194e2248c3c8c070e245b9443180ba194a176c1f50cb102e60c180b88413119410440b9970a10c43018b2301720bb42248b27069630ea32cc443027d0bb65918ab301662aa458c833f05da30c2301c0b3155231043018b190892119c621460381662aa42188ab3003631145c2860301662aa42188ab300362ef459440b998662b7405c82d701662aa42188ab3003631145c28b2700ca16845b68659188e2c6232cc4450cb130ce233844b092230cc05ccb2306022c84593835101722aea619cc49163230cc0598aa908622acc00d8c45170a0c9403285a116da0aac2208b289893112c593846718862c8c2488c4785fa0d2c5904c43860a124261fc0ef040530ce2258c3e98430c6c2514b9383c6086a218c0b31552060c2188019003e30cc56e44319606310c0c18c45170a2c9c0598aa917222aec21880670b4617b41a88b2106022e4c33a8b970a5a082c56e822f03ea2ca2218c46705ae308424a8b9709222c842968add086219d4594820b03ea04fc2f5c5eb045d31160598aa900862e4455d4c41987e0bc46204c2181662aa461082dd00722c62621cb23164e2e441a78aba9883112458c4209860208225c2cb85164d30fe16b80b315520b9461dcb21186f11942484c3581660b945544b8581662aa461a8b2118762aec61b805d069e2e145914c3d85fa0af261dc05702da2bb40e68c3988e2059a61ac0b315520d4455d8c35186f2c940ba8b02986b2e445764c2181662aa416b82e105ba3082619c1af184930c619287b2985f078c143821a96fb107c5be4c2d84da2d5a615c099067d30a60778b3a984f041406b4c258896053a2cac02d088a308c0f9860b0b2a04fa611c373055902ce0598aec98432c8c58c84490665307e233844b02d2059c0a88b47029d30762288150983711440a740b38192060459380b315760d3c5914c19835e053a2c6c37b071e1634308434580a2175219fc33f078a0d1231ac1d10c692b0e1c78ac28c9b1934325437b809a0dea60bc4df177a1434310860695832d94207447f88fe2b0260acb6508f1304e2308447091d30462198478981f17842dd4c0d81d2035a325c0270c952f2e22082ac978f17b40044ba78066112415e4b958a7a103a561c38d15852b662358169002e07a406b49d587e212061bf83d3067906060c0804f0c6d11fe1c7839115b1103e240840f08fd274e03d85868ce30144167462b80a218aa333c4610921198618e807e8cbf274c4ea83dc8cb30c941554657888e1242326cb65086e11ea325c325176518ee22682bc8c73082c2954637839e18d623581668c5b16cc004462b88ca0b4a2c4c3e50b11149623785248b230bc42c8462585ce2f2a199c2a106650e5614d83948c4704ac5ca45ff8a962e9a09fc12b027d0aa614c82a8858f)) (q (ReplayFast.packedGroup 6 0xf441e483d7129512f64aa844702da119c247865701520f6c1e883c907ae12f44ca865f13be116c29682d708ce0a8c02e82fd16e6259c4e883890032305c4ee44bd87a205b423383d7097a017433a8b7302160e7a25ec04b02de02a425e49558096119c0b6820b02ca073c0b4800b1342251c1e883d70cea02a41ed83c9129712f40b789950cbf0d4432f494793b605bc50e44bd941e0d444cd404b888e05b4233848f0a5a195c16b80bb01520f441eb84bd129601645bd8bd302d225cc4b5820b08b6012c1c4839b05460bf44b389590032305c4b7404b928e119c5b9895d071a2f4c4b5845b0a5a25740258bd50c22188428684df12dd12f60b68467017602a44a384bd0cea05944ae81cf06a225aa25ec0bb02da03d42238467091e091c12684bd0435253e01f89a0829b063c05d814d129e275c4e7494f92aa253c4b1414d82da113c4d081b100760534120824d04050c0e0d88302939f28540b989ce93af05d44eb494f82e205d44a749d792c605bc4eb465788ce195a4fbc44f036e053a05dc0c5009e02ec01749d9888e30da4d0c1b117f5063e0c78a4d019627da0c4c44b031212424c5c2a312cf046408d805d002d063e0c7898b018227da000c1750001063e04089671342015405b818e81530734054496793b2259c040804f031e060453349d981022764017805d147d27665338a1900360bdc61c816d02f630c44ec85a10b9e0bb45354c39839e25dc51fc34d147d299e1a78a66976f101c09340a9823601540544b7187de09ac2ae4b3f93de0d2c4f54b2993e60b9c4f5497780ba30e23f4c3ef0ab917762ee85f88f2b0fbc594462d966a2cfa071c62d01c51b8624e8247049a111c6098bc10a26086a36fc51707351a76085851d043518362bc856286070904126817f0606315401d82028b23007c00d89828b0b011c3068216897b14fc4bb44458b420182198c44d066201a215ec047058d01c624e8bc0805f261403889f313c614f40178951003605d417c80010b422f245b685cf0c860af415082a313ce27ac22c8bae857b0af44f38bbd13fd0af608c811b057a005a017c07113e6278c0c78445005e14f408c811b002e0a8415189e713d610dc08a8113135226dc1c782d0805f00cc018802f13ce27344d481710b291116177844505ae0bbc17a849993ce27bc158c44d0561111601989e6828f051c0dc42bd807e00f44e68bb113510ac619882bc80e326141ed81190792046c03880170542279c15889ef067a0c9415089e707920f5c4ff837d06e21b82158c9850236046403880170542279c01382a313d610ac0c7844704a2090416c82b10372273425e844506420aac30585a7018e25444f1804702de019a158cb97054627ac1858951008e0a844f382d9004e16120f9c2d7092101c60c7801903e60ac40b680710932119c4a889e705e2111c248830113d6011c2c2c5a500c513764cb835113f512660f989e700e2254417882b102da0064006818f088e26144f78bb7064a119c24c849d182610bc25c852d09ba155c4ff84410b2112664f38299088e0f2412683d713f6123c504853f13fe0df42738a0308820dc45de84df085e116c36f860109321612038c18f03e60ac40b689e7005e26a44c283c907ae0dcc1bf869d13de2edc19282e900e223c234ec44707a20f5c185849108ca118c4f58a0307360b641c688f48b4b0bc42d242b183e6279c158895105e200042d2c5a116da2f5c4ff42bb86a2265a158c18f088e0ac4185846717d90ac60f989e7005e26a41b983d707920dfc4c289ef176e0c940c287ba83e7063c1288241007e00cc0dc89cd12a2076c0f9844705620c1417e89ef13d60d2c03489fa83e700cc4a8803d007e27341e483d703e60cc41c082ba83e700644f782f7000216842e789ff05da278a0c7c69d13ee26140c789e7006625442d282d705ca0be40f945a58066254401f89cd03b6169401241db82de278a0c7c98513ee1a7400c83db07920f5c153843d06520d0c0c781a5139a00c401d895113520dfc17881db06e6182c47885a70002018c0b68047008a27ac4db8b710592042c0b441f38fd227ca0c7c3c907b60a9c1a1898513ee0ca434e824104a206fc0c7803b03e51b36023806283e726a415383c907ae1b320c7c3c907b60a9c1a1898513ee0ca434e8019048209440df81f312a22734194843d13c605bc01287950ba6063c5c382ab05ae0b743f4c5d513d507ce4e6802f13521fa40f989e28fd3090412687e89017011403047e983fe1fa2366c37f06e6202a34ec24104a206fc1ed81190792046c4fb89850d9a1a7462883428d3b27340d2811902361a7419489e718a30a8400b46cd930a27dc1208251037e0f6c08c83c90236269462a80170686279c0b682a3065210f401389eb18ae1b3415580770c1625442d38c5098af0b6c16e89f30316254262ac1190236053c212801698a709dc148469d8232046c34e801698a3011c0324c4f87e609bc2b14c4d81160482625c0ef022d3126226837c988f0f8c594449f8aaa127c1ee40f181e20e0a622c3fb0a9a0f942c54c4186c60dfa61ec19d03a504f614184cd0279179613f85e49877185c20643cd87a60f341cf4c358516300628b84090ae5228e2918c0090bb228c43d822510b9228e115821d114530ce1458574984701540b14c018216086a5fec285080e) (ReplayFast.packedGroup 6 0x18ca50ec66f036d286613c829293370a0c4cd41a78322069a50ac5190435283e5a084da8bbf0fc419d45c98cbe16ea0e4c5c90bbe0722079c14101e5282623584d4940709ac5a149ff86d2144427349fb850a101c59e8bfc930709ac4c1498584d60fbc4c249f792a627940ba89f493e703d44f54171944e29940b889e08a4f118c29349ef88020a140b280ff167927ae06c811693cf074c235804f809e05a22d8c28b0b61278e1b88af693bf0fac193855c93bb174427d49db84be156a4ebc0f50249274627f81b68b2f165c2fb49cf828208124e6c0ef0409272e1c385488b63134426785b0938712940d48131040126de2598566936b09bc2b349a98cbe17d24d0c225049b0974126499b88062aca4cbc6750741265608482cb074110860db842102490f0e1e183d30685260613c8980930f2ff45c08bb6930b15745af80a8930719945a783ef0152157404084a518592606331866d12e704ac2fe496f84be228a4b5c22515c5259e08a820492c70524102495d81fe10044acc28d166e04924aac11903ca2d124a5c3ef04d6252c08f495198462ad24a5cb5f09b51f3e4a8894b0f9d25461168223115d191e32384ac929708943d4494796a20a4a451cb350359202e102818b07051d5607a81168dc309d413b87368d2b122c612465f966a2ea226ec4dd0496063a26ec4dd037d196e125823f0401195e245854889cf079c273464d890e1512319c201040600ec0a7462b89161512312c1e7173d188e2ae84bd897a19b2304c5170c6516c65a281e7085d1696385842e87a30fc415783d106f9165659a8126855b09a41f584ab0aba19ac14b82ac8b232dcc18a458584ee09cc3aa4163809e058a2b2c4d1085d14561398b4c89d303641c144dd810202a226bc277024d12f62ce8292894300dc60c449981fe0f6e200812487a30f4c19d43ab855e0e960778382872b0abc1c1437789d2182216dc54d1739019616d806480970be4025434584be311a175c2eb0c990ce622a8c108033110c00c43378512228a00ec01d10150cd62038ac88663112462141e1825e07820cbc12d032d0cb613382ac836f101c0db416584fe0592181c26f0ac102a613580a885c3060c32b42cf87ce2efa163c2f117ad00ae0158376809b01341ca418b807e306a061c18b01850aee1848ba6856301741674153807e054a156c3ed189909361f6829116a231320fccb8917be06e20dbc2850ad5063e13583ef169e2fac08f418784de30fa0b2c3ff0c5504ae2038b350cde0494106856a81c701ec01180e281f32e6c2b5407d83a601f457640f384da29c410040bb84be29ba054c3ef0241028e28b8542813712dc2b2406b8a2a196a034c031030e2682033c32d066e0f72032c021086e116403386250b42167c5b68bb9055a0eac15e4055803e10e43124053806a01ac079404b886e2f5c29b8c1480830c241a2403988d2134a00cc1f9027d000600080ba801f05fc0a6400b801e10ba000c00b0002012c0c7803913d6015403489ef0032014c4fd8065005e028c0204065831e026c005803913d601540258bdf0152279a029c06900722cfa00cc01b00322612020c04700ca167c1a68bb9132e014c020409b80d227bc0c7800b007227ac02a800100be012c187809b130a006c1a5858513f6280c051c46117ee282204dc18f001600e44f58055008e012c08d80190672026c0d081b7139a01942d085cf176a110c4ff4069831e002c01c89eb00aa0004025806913ce008405189ea81530084051c0470b4a0192034c3050561015616b82dd05c2126201cc2a312ce002e005802f0072279c178800b005e00d44d48037139a00e44f3804b0b2a278a000c18f0002015416b8bdf02c901564f9800100aa00e401a804b13ce26a405689970086128202ac98b0002012c0c7811b13d6011c00c80650b422db42e7805500d2026c01c803513ce26a41bb89fe80d30c8419a833913de2ecc4f340558096063c0d081b70c46273200cc11b0032008400f89e7139a0ce40db809a800300bc02a8000808326dc1ca8a02800302a44f58069005e010402589f305ce0164000801b00ca167c5dc8997005e01640c7844f001e09341eb83510146270c24e846b1782134c4e5856f09cd028e22c837a800311641738981170a00044c34069815200bc59489eb00d207140ae805902ae27cc14d802f0082012c2c880650b3e16c45dc8459058e04ac4ca8983136a01ec05180f901fe1a542c1412b805e010402580650b3e2ee422c82c7053616c42d0812b132e26144db807b0b0e03e40514069815201a426e89ea80d3017c05480cd0b222f0c01780410096063c24e8331165227cc4f38065086e16845b682ab09ae0c8420f8068848f148c1d241db85f60ac20b2c9f305e6279a054c05d005d012e0c7804b0152059405dc0bb12a105964f9817513c502a60b6844701520534017800f02ca118c0ed849d17b6304a0edc9fb02da02a40a6802f00ba27ac02a82ba82cb05940b680a9029a0164017416588ce05b422380a9029a00bc0078251048e09341eb821b00aa05940e9849d09ce10ba0a6c03713ed02a605d895103b62732025c18f029a05b41e880a900960c0c4a343d188ce18dc0e7800f00b21b840b240a982da02a4181c9a100160c0a054c44702da119c24780a9009612f41e8805d0cea14745b943d187b6))) (q (q (ReplayFast.packedGroup 6 0x2b3a547c53f090e112c22384490912014c5428a8f0f621f0c27a8aad0f560874567caf505b20bc45674aad8a3a0ea43e44a8f8a7e121c2258447089212240298a8508c62ab456888d109ea2a3c10f889b0a3a0ea446c4a8f85b20bc457c8c07151d2b4629f84470892121c225848900a62a14556846304522b3616c82f115992b3e243846315f2301c5494acd952a301c57d4aad955a23441148af6957b0ca454a8aff017e2ac2557cb0115ea0ba4178832915fa2a4c05f8aae955b13d457a83a90452087c46c851d1135014e181855f00522fec02988e1026722fc1d888d080a72b343db887911ee2014479822901c204cc0458abd00a62ab2566cacd18ba1f0a566cacd04522b444424acd959e09cc5668c3117ae2b461d8887e959b2b445668371102209344854bd797ae2212567cacf114e0ec44564acf8a3a0ac45678c3111060eb44424c31826632145eb4a8589121124225848711ce241c6188c87124a27344478a85116a147449883ad12712a163eb8229120e082c64486751509322633a8c88990f241c1d88938951f2a3c1b88a929863121c224848911ce241c3eb8c87124a0ea4498851d116a09cc1118115156a09744478c3105192b3e56682d9159d2a1654782d915212a0e54182d9150931561ab85df05d231521ddc3bb1535322e484851711f9322617882e515e605bc56a43d395360ac416c8aa4878b0f4c1e2837c990f04541c14c8587622042555c115155503e61fd80f899070fc41be43bb95ae05bc57b433f86e20eea060c0cb01820cfa62ec3b10f992b6e56d82d915ad2f565ea82309843078c61f4be3851615c2281c2590456140a400c4af184105ce12c8c1280cb098c08f4047808e019202ac17300a9094612e8800805309c462e4019805200620ffc2510002129412081be81e309745f140d183fe03c41be80d107052f9e0858be6901703bc405480184ce200248dc91b12020e9c47d491b875a0ec448d4c81875a0ec43734be397c604821b5c0e506d520ae415883d13de20d263fc629081917162e2840c98fb11c42174c7b91aa0e9c46e4c7984ba2e92169c41f05a531de1e983c5070131d6133811e98cf319c33c40f981f21032639c3fb179531c6122823b040131be1fd8279174931b613c82da900309ac4004c0d86ce3032635c25d0241286612f8a188e3f113c260436b86d61c7a634c44b04012cde1f183df11a924d659b8a3e8eeb24d41d783b30ee924d63bc83a70f0124a60f2810c923b24a41d783b3123924a649a83a71251236e12e8c52917b22f41da88da984f025c00b4c0d83ca303238fc1e5184d1c6e13b82928e33232419687fe844f089c38d871f044a1c622e2c5c50249261e125823f040d233e4c388db0766233a633c5f3081931965a0823098c71e441d9877a897b097c25e89da98c302ec12f8b4c98bf0ff413b8751881a1714093471b845a088c3ac47178e2e088c396462d8c5a049a113c71b0ece089c3a84acb8e4608943954987875e0e9c46948998cde2cd40cc81d5050e261a3f4cbb517b21262318c32d16a228fa281c2790c62140a2afc3f30abd1ebe13c82770f1113c61358b4f0cca02a43f48081113107f627881fc8f5308a456544fd89fa1ea43d0821d0f5d317625a8560959704cc5654c5b881230ca109c3f306f903fe07f821298b31d540924bd3850e2f4a5ebcbd70f99315e12f855c98ab0c8c4794c518322098411c409b84e2026a626c2710ac5311e10e862c98872cdc5644beb8bee19945f54bbf84562efa61cc27f0b8d238e22784b883fb098c0fe8bb4915f145c5e74899894a06f2443c523179d139655485f683db13941b581ec90df2264437888710bd226644c8887115d22664718221113129be13c8a6e986f19ec2b645e7966a19bc4c342118bce084260ac25918292ede12e829296872edc5a14b5f976a2d7c1674c3196a22ed2284cb4f0a1119ee13586730cf617f613f85fc8a8f14742a34c2384fe17da60dc3f30ac5306660c893a83fb03840fe4c19899a214a60bc1e904352f565ea85f4982b09e4609c22b0521221e10e8225110d22be11588ae97f70fd4259855e97ef11942174a0f847a086a284c5f7143109fe1358a0e842709fc284821302c9164e06d80df0b252fae5a9893697bf07a412a4bdb889605425ebc13310392f5659a8b3c97a72cd433784210496261a5e1c51d021625dc1d04a7194e20f4c5d64bbf851a2d045a94bb781b22cea5dac26307d2038408f4aa984d60fbc5a786651551261e1428986893309f424c4b5d8cc6125a554c0a916ba15722f5c3ef155217aa5d9c4630a55287601f8c1c941f2d3c3328b4303ee136a2dec25f141e0a3227ec4fd10be08a444c44fd843e088c43741fd8b7a07f20ffc2a505420df201ac037006a07fa27cca1d0be9104627e841109f12e9e12d81a88acb133c2b2463384de18cc2b34b9d840600ec100412b84fe04ac2dd4b9b880e0a140924b8584de2e061fa856696eb09bc5d04b3f850a04aa59ec285176d2ca621085f495db0d3455b4ac984e60a3255ac44b04092ace1b18a71855e2dd2294c46f0a5129be318856c8977113c25d4a6b86c60fc4157837c80b30164535420f84fe101c0db820f024929ae0e9846b02d11836137860c94cf0fd42b14a4d8b3628fe12d82928843101c1428b350cde1082319c201089e) (ReplayFast.packedGroup 6 0xb5c1e9840f00620144151825307b212ec05f80b500fe005c286836b0ce1143602682530486052c0a8844f037d12ee16b834307a6103c24482f513e112260ad8a2d171227d406482d488bf056c4fa42d5809a0f641e3894f05aa0d021e9c2f902b60d0c1e98a2c88bb29444a789f0881f0d0c4ad83d388a20b9a1a1c2ef02b60b5c178896500a22df4173415b88960d0a026c04d05ae2de422e404d809a056c0bd817f02da27d401089e5140214e42078bdd0c7d01361e9804d02f60cfa22ec04d02f627b219fc451067d10c622789f8867f27b4173c5550aa60a8c63e415b82f605f44a9404d82f605f44a9817b02fe27d40b682e708622e5419f81cb08de056c0ac85550aa611441508bc105ce11640bd863d17720af41c48a0713fa01341a889b90bd22662218c17b13c90f4e0bd89e8867f05ec19f89e8877714dc5d743b78a6e28ca1d4c85d1126219c11088c0872f14fc51c43798a7e25ea1a1c5550aa60a8c5fb433f82da011a155c32905550cbe2aa854f065d0cce2aa83318aa200e2197c1b109750bce1798bfe86372c9c31e42dd94720b744bd430b8616256c1728a2886170b64178895e86030bbc17a8a2a857f289c2998a80841314c429e8a2283e7044c4e041db88d227f20e5c5550aa60a84228842e831310ec1b883230551061621b8435146502e61b8844109f501861c6845f0a19011613b83fd174901062a885b0807b12540298463092100ce2fb801d969e19942c484da803708945644019803a061429f8033007a006400d8aa4807b0b5c5bc4033886214fc00e818503062a341728aea804b009417282f71639009655382df15490076029846303e5006e1788b1480330b641728a9a801f014c231853f001e011400c801b152a010457d82df15fe02e4571401b88c60bdc1854019808a0b5c007853f1612014c0b6801b007a00fc0198abf15a62a5400c82e50ba62bec5e48bf3003a2b1200dc16d05ae118c0e58a9505ee0b9457f8afb0666076c1048ab1160a2adc00d804300c216842e780250311072e0c68ae2808b14fc0078045152a014c184846317d9011629f8301158a011415f8ab10036072c031430b86622bfa0e5c53f06022b140e58afb071e003c58480530a5a167c2d18bb917060dec1dc845d06162c1c182848b15fe0b0457642bf8a7e072c57d800f183e2bfc576853f17222b8a0e5c53f001e017c1808ac505fa2f443298321008a014c23181cb15fe0ccc0ed820915622c1455b801b00f6018c2d085ab011a06940c4cad303122b8a0e5c53f08c6014c007830105fa017c5e8865306ae0cfc15f8a25144e0c6c197834303950c6e007805305fa14fc02f830117a20afc2318653067e0de41f88a25144e0c6c0338343872e0b3218dc05308c60d0455d85d506361444005433f80be2f4415f83f116760b32185c36d06ea0afc01e8abe860314fc5bd818315c50b560d7818a801f14fc0078ae285630e3c1dc400f8a7e2bdc584800f152a0b1c30585a700420ac416a8ac5008a018a16ac301001e014c18582d5061d0c2e231830a8603014c23183010617060c24843018a7e2bdc584800f152a0b1c3038b8305620edc296830109162bec1dc838f16f62b12007c2b10a7e0edc57b8b0900a6118c2968ae3001e2bfc05cc30b17dd003e05c83b9088218645b682a9177a0c8c192802d160a2ac40078ad281730e2405c8afb071e044c56242b18a7e2bdc23182d7159904fe2e8813e843f2bcc1788a90826b251c597405389121124223844b090e14fc27f8053150a04d410280d9043e0ac43db88bf0446228428e851911fa0d0c48442b18a7e112c2248489026a0ac44b383bb07a61f241d4833e87a7147454d82e50cea2c52158c2b1089604d4102853f05e20dc455542b1826a122422582e905b20bc4158833f939a1f0a158c44b026a087c19f82230562273445342b18a7e121c28e82b1163a2a940648aea867f2734468421f867e14fc2248487043e23dc1dbc9e316110cfe29f848708922b4210fc44b139a04d629f84870896111c224848900a62a1409a88710f46087c19f838301b213fc11188610a3a1464441889106870ffc5e58673169e280a19fc449043e0f14243813510f214fc2238af705d20bc45828aff157a2a5405f887d07e20d0a10fc489026a1e8c438853f090e112443f821f13c621fc19f8878843f121c09a887909121e8c438821f067f088c430851d0752220a10fc487026a2ab443c41358a7e121c2258447089212240298a85043e1edc45f8229026a23dc27a8b08826b08a458483c506da08a454983d30ab231545698135177a181c5c1833f09fe14b464583b707f6319c5e5433f8706036419f83f7150f30ec597433f8a5a0cfa1e9c2291609087e29f84870896111c2248a8f159e2b6c1e9853f089611242438a9308c62b3429f821f03ea226c28e8a8695272bdc0fa8ad687a70e0c549821f113614741e9811507750f4e1c182f1022a0f4a549c3c5155e2bd446382f107e2177c54980bf06852b6e29f848708922b3c1148ad188c62b42567c4490a7e121c24484630f622b3c56d87ab043a2b4256dc53f090e1124231851d150e07d4568cacd15ed2a1e224844b15ae2b6c17880b9150d2b3e24487b1089214fc243844b088e014c54284ff155a08743d5851d0a321f243ec83ff09b62d6c5e54aad8892)) (q (ReplayFast.packedGroup 6 0x1a6c1bb40b588aa10cc034863f08f611e40ba853714410186010843300d2255c030863f0a7a11e2030c95b004210cc034804d078e0f545b6864f02a225140d784c303de25c429e837108220df415484ab1021011e5b685370c7e0ce2010c0270042290419789ec8043056c18585550aa200e4023832f145e29a422a80c912d200840308a2f00d229b45de8b650775018619780c906f1011e21882e6806f0cec01b821714a100de01b8a2b004e28ec0ad8a4b086e01a452a853700c2294c023833880c3009c51d85550aa211a426a81cf13e1011e31f8b6d02a20ac201bc0271476056c525833b00d20134023898900c2294452a8a2b086e05445b6863f0a6e284c19c8a53006e05d44f8818112c101862aa854f0e3d011e0138a3b02b6292c026814d14a20cec05a803794aa28ac1e3854f07aa0df41b887bb0f2e12ac3e24027809a011c19d8027042e06140308989006e053c4f88551015e267c1a88b6114a502d6509817512c202f44f84061808e0cec0f9802700c2292c52a821714a210dc03485550aa205445b6863f142614e44f883390169085e0d889f0830b06840f98047004e0184525843700d229440c28a5309360aac0138047042d06160138047030a0ac610b8988830b155412982430aa202041cb81be816b0e5c5294061808e0cec22580b5089615542a9818500c1085e0d789f0830b009c0238a51042e294c24d81f3087a112c034804d001a30940d0818509420aae4c483290c8e05420c2c0270309085e2aa84610aa2134a013c0270aaa154423584d281870d344cc40278696011c0f9833b042e29744fe844b01a229a4191843d00d20134250898d004e0544302860b0b5a169c06186cd12d9030e026844b094226341ec83cf078e0f5406181a11722268c03d808c842f07cc1a58047067603445348323058601a4239830d11e506c62aa854f089e06c426041f3808e28ac026834b069a28c4160899c830b011c4f84163809a29b40a6898e82a3009c15540d18aaa153c471406188ce10ba02bc04d06460c944d7814d12fd011e0a8845900ae03441618069009a154c1e3854f0aa20f541be8185008e0edc519847d0c7a19045dc85ed06f626ec030837513560444189895b081e085c15e81ef146a0e2450684b9045e107c31c406194660f541e3837d00d20134121824f0f6a0c4c08889ab00c22832023c15100ae011c22c806902c60dc41b98a2112e226c429e8111175e0c6c4e3416387aa0f1c1be8057009a1f0a0a8c05701a20b0c034804d079e0f1c1ea8a2d06fa297c1b887b506260544088839d13820e3c3e04151942e297c121824f135a018610181f70f3d015e0a880d100c228b402b896500d2013452f8371058e18043038bb91706085c1588a6116f627020a8c0d100c2297c29d8a1680c30b0c2a983cf0aa20f54030852d0a6e14c42928a7a80c3116402b8069009a01844ad89e907a60cbc5188a2f067218f45dc821706f628d45bd89ba80c3018422c805712ae012c510406188b2034402b8069009a05d429e895b05860c4c1e383d506fa25c41b8858d11f225345bd854480af03440348057145a297c0f98a170a7611041c782d1022a26b202bc05700d21164030837b138e0134510853d14022dec197818114da054453a406180d2184c3218a210a7a2804197818114da0ce453a40578a6e061422c80690a02015c1bd86110c42058c1b88a3509be01841068a0c82c701a42c64057830a1404068854500ae0d0c503405781a215141e782c307aa0e6c29b83c706fa0cbc0c0805702a229dc518838d091105460c2803100d20134121824f06720d4424d863f0c8a058c088820302a2052c20f81a1035e070c256897d065226720b1c249049e086c4c981cd02c5140622c8069009a11bc5bd850106f626e40c081c3138a0d444c945018a6e11640348613180512ee0c089e886ef1a641bb87c2897315542a9869708de10ba207c7b90f6a13d43ce43d38aaa15441cbc1cf14110de650d817512d10c2e52d832f13e903465cb830b0906154c2aa844b085e004c00583c7009a00345ed80d106f20f4c3768371072e28d21e9ca7b0a7e29fa1bcc2c3079e0f5427f838d07361bea185c44b009a123c2a8854f0af6118c5408b9708960134247855106be02d4231805706162eec1bc849b081e0f3c16183d50736114c1e9434387aa0f1c1be83cf058613fc1cd89e906862802244c3711231103e21e843b14650f4e14d838d042e24bc49986f70c26140430f405787aa0f1c1be83cf05860e6c5368a2f0686015a1bcc069146229dc01082170c1e2db45de8a748617031c185832f12a50c2e18580bf8186094c12180be8617112c161804d079e0f1c1ea895b12e20c2c247846306fa0e6c4ba834386e214bc1c6891886170c2c1bc8974861725c44ad844b058601a42aa8553079e0f1c1ea84ff06fa0e6c1b8838d11ea1b9c241842e816b15542a784b880d302d403482d7068606ac185433b809a0f641e3833d029a0cea1a1c3d30686013401d80ef17b50f4e1e383d507010d0e1a180b500d225941728a3c868702d403482f905c6257a05fc0bf019206fa180c2d5171102d606382d7009a01a41e383d5016a287459281aa816b02d417482d9147502d651482df145501a616b83d9078e0d0c1e9840f091202d403480c9017a0d045c48300816b) (q (ReplayFast.packedGroup 6 0x84a016c6fb084a10a416b82a3005a0b641778a9f091a2a8415082a5015e0df41e08019073502be212842905ae0a8c01682d905de2a7c246849106e22f9c54886b70d7e05b429682a305b20bbc54f82a1043a006455184df005605fc541402d854200b454540438812010a016c0cb005901e61fe827d0b8900e615082a300f202bc058803901660ba401682f5161a063457240b3805a0a8c1508b0b05de2c6c0c68ae8816300e401682a105be0b641718b17031a2b9a016c02d05460a8405940af80f20a8c01c80af05ae044c08a80b10852109405a82e905de0b6405cc491163502d615182a105ae10a421280b516162b1c171838f162e124c00c83830742320437a40b585ae109415182a105be0bd455c8b0d0cce0d3c58740af80f200e415182a1015e02ce0598a9705be2a62059c2e905b22a72057c079007200b6178802c815704b4097823880f3015c1ab826b07de1a1c02286c480870a8c15286de8073010c1f782a100f200e4314829500ad01e6376804307de015c1fc840d0c522d3c3328a0306ea136a034c6290529010e02186d280c309e4148405f80f2123a02bc42b0852109421685a4809b1bec025c3a70dd9011e37383af0de1010e1ab82a3054201d41874039969e13a4501403781022612016c2a305420bdc1728b0a8057110c016813f0171004e009871c802b14e4059401388ee1e2a006c9370f9a11dc481400b8016003400a802b06da004a015c015001a002c0e5802b08ce292a015c015001a00ac00581cb009a01a42358a53006e0ce422e4037801a0054034800b0396013450e81ef0056295421a8243049e080c23984530c7e193c27d84df14ae11b451d858d137e27c40888315060100ae00680150016072c50985350a7a295c2318a4a8043289c29e8a64802b002c0e5801503560c14010854f0aa211bc2a2857b14c90086005801503560bec182830703960f3c1ea802112e2255c4af853908de15141cd8975071a24ba010c00b039600540d58305009a00840ba853d0a9e15443ea857d0a9100862a7855108de15142bd8a26802b013400a800a8027059c16a89f0801b002c0e5846f0026002c00684730a8a00840e58069079e0f541048471073601d447f402784d61e52009c3890026008400582ff0ce1004e0108013071e0e3408989c8802729141c8811313790036010800d00160134009830914b6253c4fa40138016013450e8013035500860138021067e002a013c021001a002c228804d129e0b9c5204021801a0d5c00581cb009a0b0c0108301129e009c1a58a68804f118418a402185860d5c00581cb08ce0c544fb804d00d21eda006c021001a254c026800b031612941298243004206fc01389ed009a002c0c584a504a6090c01081bf0156030a013c04d0016062c17f809917110086005835705aa059c0268015943a004e121824f187d003602f83570016072c010800d08be005418a8012802b11844fe834b13d9003600583570602072c228801502b61184241800c802b017c00a402180be0d5c005845108e6004c00ac2e70629004e0058069009a0c044fb87b6801b15442a7857b14f20d2c524400b8016056c009805f001a0d5c18b8b78801700341ab833b004e002c00a8a408017009c514800b147a00341ab801300be0c4419d8069009a0c8c3d981751421004e013801302b60082009c027002600864af80c5004e27b200ac1b113d9004e00683570676004c00a802112d206c44a94021804200ac2aa833114d100ae151800d06ae0cec2aa8553089e06c40ed842e804300341ab833b004228bc0d889e8804311540068069086e008423c863f16da192c0b1806908aa003421b802108f218fc5b6802b06e20aa408a8056804300341ab833b0a6e03445364015802600341ab833b14b606c44fa4013801a01a40098015004228b452f81890c0e16cc0898115138226b450b81f717d1008601084bb14610086006805106ae0cec0268249078e093c1ea832308e219d41be80210c6e29d41b8853716e61a74486402194020f541e3837d001a0c8c1ab833b00a20dc4026867508e22dcc29b8c0912190056009800d06ae0cec034804d12da256c191805d0c6e27dc18b87b280270034026801312a60d3c4a481cd12ed004e006835706760b9c20f8013002a0d3c0e1899c802b01a400683570676004c00a8455004218fc0258c10804301a4006802116da192c05e898e8043011c0c44013878e0f544f48a010646004a00aca5f001a28b4191835706760f1c1ea801386fa0dc4485400d804e00dc01084a50072003400980c712c9004e0ad80bf12bd003601c8027008628f4005c467009a154c2aa844b085e003461280150026002c01389ed03aa302a021c03902b628b40ad8a5f00ba11c450b8069058e0dc429d86071706180c1dc4039804e010c01c8a29066628c201cc043006e018401c8027015e290a01cc5550aa2031c01c896c80c3010c01380611486009c057c3d313d901860218333143e05d40348a1f14ea0b1c29e8ac0809714dc29e8a20808700dc22a80c7008627a44a9804b1401010e01b80c708aa008403080b516da0534010843300d228840ba847b0c862f24519843300d205440ba82f30086263c05789a6829b00dc0108455018e018405a8b6d093601340a682c714190536219854f02ea1f5c1ea83c706fa) (ReplayFast.packedGroup 6 0x47c2e580bb019e2cf4024810e85df1e943ef8b2918290bb613b828703aa06640ae818900a6023c0ff825504ae06c4174815505da1e94115840512b203d410d85230f960ebc3e842ed8f460bae13b8bbe816b05543d8408f850e07540cc815d0312014c05e811904aa095c04a808f013202040ed81b105d2055438e87b1016a1efc3d283ed024216ec13b828705822f4c11587df0fb6040c50a40b582ba1e8c5af87c301ce0d9c08180b480a70a1c2a9855103b615545b0805283130a1c11e81e903d602f40c442e9850e06640ae854f04e20ba405e811917bd0ba6138854f050e06640ff8b8f031106c613681b085cf102428b8579051615ca171c40905c50b9610e818280870d6402142e38216221a170c00b0cb10b7e1f98b3a84f709bc610424387ea26da05bc243016d072613d81c885bb10245cc819f03350b66204819b0ae50b5e2bc8c1a85ab2f4c2fa42d184e212dc56e42c785160952161c0ad037103fe0ef80fe85830fb407842bf84ee311c24c413584ba038409a42bd84ba04d215dc25d07da047a158c4f309d61072155c25d04ee0aa60198292854b097445142a38bee2862150cc3902490a5612f85150ab509961f180d184be08ac068849684a7228c092424f87c6276a124c25d07fa0f9414880f10bea17ec0408b350be6049c206809d06ae0332123c127013a033210fc3fb0ad908662fa8a3e842f087411841f5958611fa0e6c409115d07062328bf880e301c40e941b183c600d4005820082fb0e945c489cc809f05f402741a584ea18c20cfc19f1001066e290851f0055063612f8622808f066402341898332076c0ea804796ae011c0dc418384ba165c0e54181969e2d0a0b8cb35165905be5a78b4914050536258802a827f1274234802a822b097c38d410f8ce619e45a785cb024e038e50180e3015100b60168564808300b4020407d805a01f2035c02d00d501c60168070819300b45bb40bd805a2dfa05ac02d15b10156016819a80a700b45e0402b805a10ba00bc02d002d008602885be803f167410e8ac8802b00542a785510af9005600589e10042299400a801f016a25ec5bc80551491008600a801f144e002c4f080b512f605bc121824f00422a0453f82010a8607d426f887b00560b9451c8a4908920b9a010c02d002a15542a98463017a014c217401f944e14b401080bd0a6a2a0200ac0b512f60324532800b13c2289c00f816f0416005453f40c9819229241738a270016278405a897b02de007c2248a7f14720bb42e98b87058d032601685550aa6043c5328467085e03240c18a0a821f0b0c00589e1016a25ec2a983cf0492154412783d5021e086c02a852d0a49043e00589e1016a25ec10c82bf00a90326513800b13c202d44bd816f0486093c2248c6914fe0b740fa879c816b02d450540bd8aa6154429340b58192289c005810f027e05c453280b51502115c08a40b5805a29642aa8553017a0604237842f132202d453c844d08aa0bac51c41158016278421c853d08fa18fc2e78bb1022a26ca09fc10f017a0b8405a410f94b2043c1748a38821f2964087818d07b20f1c15d82df1492276405e8340821f0bd453240b594e6296400589e104a60f6412183c7068226440e08327034a200a02fc947024100d6016828703c62d1c4aa811b03fe00d40ae801680af00fc0c58c2d183901360168091184d011e016844f00e1010e1ad88f280730ff41308277174900b6385803900860a8c152802d0d120ebc1d986830d0210241ce813f021e02d2016c70b0072010c016804707fa1b141f281b101b22cbc5a78629081a0d5c02b402d8e160ff401c80430d8a0a8c152814d08120e7407a8b2d166a17d4313802d00be0d5c026840c805b00b4385803900861b1436b815b0d6502be4cd8b31175101361f2870a807300e42fa86c50412085a01cc70b0d8a00e415182170cde31cc27f8b35015e2cb407a83a1009a0e4438140af815e1b1438582170cde2cd40c481cc815f1c2c01c868b009b02bc02642178d8a1c2c1f2825d042e01d4346870b0d8a0a8c150830f06ae011210bc6dd0d8a1a34385835b02c5084e06c8134841309e45db41f78b3a056a0f9c5f518a5076e0cc81d503a507361518bcb09fe0e8407a8b2d0d0d072e12e80608387036408f41b185420e0a023c04707660e9c37f41ab8bce2da205bc253035500be05b80ad005d06be13b8a3e8357002c0dd418987f60ff4346405780ae017e15182a1061e10a421282a30542017c186418584ee2eda0bac21d04b2310c24c416387ca05d2025c3e302c5010e02180390df61c44057804a82eb097402241678af2026a0b1c25f0089053620482a3054a05320adc225046105461ac840c829b042c123413f80721a2a088c1e3018503465a08c5281970fd430640c384de080a05fc1e30512285205cc265169a0b3a05ac2a1054a0fcc1bf40b3845208c2058c0f51659015e369802d816202cc01682d7085210945f6805681670b5c214842505460b6417782e9016202cc05c40b1818e00b202bc2a30542015c58682f51615015e17182df162d00b615082a3005a02c416b8429084a0b94178848d092214b410f801916262c4402b84df02da0bc417282a305420ec40bf8ad5003e110c17681f513b902c617282f905e22c32016c42b08521094216802d075a1692057c2a1054a))))) (q (q (q (ReplayFast.packedGroup 6 0x6162fa8663052205ae29d824e829709dc49a8ba8827f0cb430b815082570a142a68b350cde083c2f7403b8076052a025c407050a096414985f50cde15b459a8b3d069e012a062c00304c60a4c2fb8b4f07de12f40c680a91406126c03d8593056101461038131174d01361f68285058204ac6354021800613bc0248b53129619ac06780df052e040405489d30b69001e1f8804d05721202002c5bb0c4e198c05489df0819000e342870907fa0f9414f829d000a000c2a5826b077e17642e1866b09b616243754005800a152c001c0030e1d0016002870907fa0f9414e829f077e170c00180d9060a019407786b0800b000c002825d04d61b22002c383053a0a7c38483e507fa17643358003000a12945b880070dc60abc5f886d906c60eb438040078e120f941fe82e10c520542002c70907ca0ff414e829f077e170c090808118ee0b84314840d06ae17643358003171a00145b881510dc5001638483e507fa0a7414f83bf0b8604841708629081a0c9c35d829d053e1c241f283fd077e167438d400380a2000c1b183f3000a001c2af8c490ac6102411d82410aea127c16c400584121c4c361827700a2000c00280c500422cd42fa8c1300360b8c09f40218e120f940628051081209dc001836307e62cb407a8bcf1606148c0b58c130bee2d3c08f80d906fe008408b416b86c60fcc38483e5027e056c2fb8b4f1692047a09fc3f318521ab2062c5790e19001e1048712800b097413183f318521aba001c003000e001412e816a800f000c13b816a800b000c028870907fa0f940b5800700ea04fc2068357000a061407a8399165a0c5459a853f0bea031438641858e120f94001800700ea06144f5811e830b0014028800302d608245a785f7018a1c3428b8712818b1c2429683b30036095c29186b4800b000c0b5805107121c241fe83e5053e0a740c285bb169e2cd42f085f7024a0a4407a80050189061638483e5023e0364001800700ea1d540c24007800e082438486db0d9e15e41d986d4818b05ac10880c5140908463848213022d0616001816b0e122cb459a85f50e35001e104870907620ed437985790ddd0016104841b000e001420b8535041a0cc4285416b84121c241698328827f18a45a78627166a1c245968b2f01ea0bb2001c70907fa0f94001829d053e0efc2ce81850d85000e14d8a47053228dc0288709000a000c20b8413027e0ca412b8bab04221bbc1d8816b0da9084614d8a47053228dc11b82350e120ed41d986cf0d6a0bf40ad822514c617d4298821084af082438483430e2904fe14d8a47053228dc1048709000a000c20b84130a5a04fc37983b10db605ae03a82fd12f20c44531413f8536291c6008bab051605aa028c709027e0c34384813f06360bc418483e5008a1c2418982570af20a6451b829b148e01444bc800500060bdc0318bc90c860a6c5238299146e105c209847914c6119417e82cc80a301d4028431b85e21c241fe83e5053e0a741df859d0e361c2409f830c85e31c2409f825d0619095e104831b0e1104fe09f83090e1904fe38483fd04120f9414f829d027e0efc2e685c304ae1b2c38282f1165e0eb407a80d905d61b6a12bc3f30e120f942bc82d70abe08ec12b811f01b20e0c1c0844d079615cc2ba849d00d504fe18487090df20eb4104871306da155c20d8299000a000c209829b0af20b5c2af8a37148e29f411e823b089a13dc5cf8655027e169c2b88063004225e2184c6f9075e1c22104c709053e0a7462285f704121c241fd83e5053e0a746228629081a171c33983090cfd0d0e1d986f286830364032433f8a361444015433b81b20b7a182c29f053a0c1219cc075055e0d7c18b422184ba25720fec36909cd077e0ef822103f90cde25a8566866714bc2ad43318b720402197c35f14e10c46188806286531b1c1d986bc864b0abc1af83c506790c8e277829486371c141d386f286270c4c37e83b30dc90c4e1d783a70ddd0c465e48c02861b1b041d386bc860f0c1c2b642d38af21b2a028c05105a60e8a185c0f5141d0c265fe8307869e2cf2182ca0307de303a180c0c9002e0ae41bf42ff96a608ac63242fb856a310217cc1e3066d00de15783d1078a129401b8bac85eb157425283d085d3075417442f384be314a178cb9b024a09dc36542ef966a172c2fa867918a614d45e542ed81b20bae03a8116804311b401042e1853a0a7c2c542a187e20f141be85df06ca12bc015423384f2097c1f182910a6a14ec31a8c72845f0ecc3be41a38466068c02f420b84ea2e920f5c9a90c35062613485ff095619a201dc18b00760e0a08cc0cf0092160a02ec05d05c1043e28981eb043500662a180190a9102ee08c80bd03fd02d613c83fb186d023e0aa87b1016a02ec04781d505d205543eb408f850e07540cc815d0312014c04781ff04aa095c0d88155021e082c07a821b0a321f52105c20b04ee1e8420282a112b1082e13b81db92de2cb20e5c96f13ad043e0ea828703b606c40ae8189098a05540878277041627ec5fe84210cf219ec2dd85f50b961a4434980a91406072c59e807b019e008c1178049178d043e0aa87d88177055438e40b582aa02d438e828703aa06640ae818900a6023c0ff825504ae076c0d884c505d2055413b82ed05de0bac3d386910d26101c2b689fb08420fbc33c85bb0cc6) (ReplayFast.packedGroup 6 0x7ee1b183f5070104065e7851f061a0dda06ec0dd020100362398339001905b60f88c5082770a2c2bc8bfb0276299c11e816d005a067c015416d8af22e7a09dc42709a204ea072c16d00e6075c0728a8883e712cc5c241e183220eec2ee8ba6838f078c0aa8632825f26a409741bb848a05de12581e700e1052616a8290826f011c488406384ba09dc108405f87da017a023c8e1008e0524031878704ba1f3413c8631103a05dc45689ef04462b2409b892a82ef07540d881f30452221209bc5f5019f08dc21740638e0e1e1c42987cd0013097420382790a9a0a4c28485f50bee17e422082bb166a19bc2eb808501122e6c0938bfd036e033c0248003099613240e3824f0012167c11c812b09c20a640f08137045205e40bb847500c505260238073029206ec0aa8787115a101c1f6825d0022221410e818313e60f52008c15701d6273c00880ac837720743c3808b02aa01344564149808e1e1c057885280fb15e4158404184e206640dd8b57051615444aa814900fa01041e489b481e7076407940eb83aa083a072c241088902b607280eb002d011e47081fb07da0d2c49d8787080a0b044298047115a0a2c0ea8551127202b41cf888504da255422482230f9a083e0ab820e873f097410e8b5f07aa088448f80f5039a24aa056c1d5126e02b4068844904da2212023c787127209dc2a88437110a10d449b8047072708a40aa87cc858307ac49c421b8a320a2c0ea8199021e086c016823d03d21072023c5190516075413b825d05220b041ea85f5010203d459a810f0436049c11e809d008e2e2a1a5c81d055a24e20fdc1fb11c10bde07a809d073e15bc5c541fb9276115c3c382f70af207ec014891f110a2ed42dd8b351752214c0178c35115a1fa449542f78f0e10142a7893705ee0a2c01780ad115a07540cc827704e209742a7829105820f541c985f7010203d44958b4f16ae0954204834b096222140cd8bb5179e247a17bc9370f0e09dc12e88531752171c59a8b4f0bea110415d808101b2112c3e683b702e62212014c579060612c4014854285630a2c17b83c1186615cc2678028815b07540cc886f0f9e25540ab83b8805f07540cc828b04e20ba405680a7005e2d5c158815f0299115e40e878704ee18c222ac22b0c590ede0ec83b683fb066c0fe43b782820eda228cb5111b50e4e1128220825f314c14882750e6d04b6096812f0bdd0d561c98354827b064409e444b845a0a3a224c4e505e507ce44c81f2888707545ab444187da31aa176c50505d910f618b8465061d10e606780e2886f075401a443589de08ac2de4433880a275a218c3e318ad10b65ec8718870b0fcc252832b054e0e121e1c32d0fc90cce1ac83c2847f06742164203849608fc1014051832201420d1c2790432097c4c0812b03462dc2119c25f04f208cc0c285f70cde19941998c72879b0f3400d402196a6198c59a8b9b00422cf2217cb35173603d44cb442d850e2f12215c0a50853029c00b438d8516102461985730a3e1344138814d0ac10d2e138828b03aa25541a583c9179a00021a5c28b03aa06641c68c2d0b8202540a4834a800b09ac1f08004884b179c5ae441d817a095220dc4cd06b60b6a20bc3f90827185c1ec44118f1a17fc394420f817a083a17dc3f305f5103e1fc83d8844309f4110432587e20c921ecc3e102a100a62bc8028857303b415c437f84ee0dfa02ec98b00b90606135818087ab09dc4ac403384d600ca01ac26d00690f4e13a827904ee1cf21e7c27504ee1ce21e6c59b0bc90f1e1ac835b11710f161ac88c687870a041cc43bf83b2083a1ddc275147d07de0fb862e877302f45a5429b8cca2c6414d41f9971207e40dd43b7930e2d2a0f6c3d703d9007600e85c68747041408b4255837e113c0dc41ed87aa07b412a439d8b922ed21cdc8e5076623421cbc26b072d0e66050834c872f0074339438f87e630a21c6c409096212d4020819b1731084e12e821286ff09e4139875c86f713b425e437981b22aca1bbc02d05b90dd62bf856286e70e7c1cd810918090dc646b8bb510ed0b86314862f0b3a0b821b4c5c7166a17d4170433791ae21dc5af88ee861309c419b40938612024c00b435396561032163c55103320b1a1a6c3fd0ea10d2e020807c86870d0c43988eb09ea234a1a1c65d10ea13b4435433196f22f9a194c2790c4e25cc317431f8afa150a184c309002d0c6e42383b310a90c4e03f83cd063e0cfa188c483090e00aa186c2b719050c2602a8660860b042c61742618212098217ec92707622422166c36307e22c92130c105002d083e0a0865b169507ee1388c1a805300a4035405f84ba017a09dc06b17c504e6130866f17fa116c59a8507167e083c07b81fb027204ec16642f78af23132080c10105e316dc004414d896a0532176c4f902b5007e3178259003d0b8612f827f18a5085610a84e30a510b661318120807b150c01e854885a712941e142b985720e0a166c24f05310a6e5a784dc832f065c14d425789f6194412b42b18aa62e3a08cc27904ee1e12001c00302310a7e00182b081c7000c071429d8006164a004c00300110a6e00185f08533000c30f425780061872127c0030b1d09060018586846f19bc4e8423587f60d6418c8ba9014213341a9405184de1294028421193520a4a08ac5f70229082612f809d0b2a)) (q (ReplayFast.packedGroup 6 0x56c2fd85f302a1050603080fb0282018c030828111ce23941f183b311a20ed445f8a6b02a70f141cc414181f6018403188e507660e3c46840fb8efe018407d85810eca09d43c5878d07ca08cc3c78bab0eae08940ad8c610bee17ec3bb8b4f0be60d8c50180d917e20456207877081f70e3c07bc78b07661dda079c35b0ed903a65a7820a81c70ac451f4061805620a2026c413065900ae0e3804d01d2045441b83d30056087c13685570afa0504030882e8057045442c804d038e03a408a883700560f4c2ab857d043e097c4c08431094a150c2a480f309fe003c5b5833504462cfc07b80fb0d1e16ec071414182a6211a030c5471786122c198402b822a071c02680e9106e0f4c12f826d07c614b433e873d07f6080439980ef139a30fc63b89630282308412581e70e5a1c5c1a2829500c229bc252849b087617d426284a30cde00ac63984530a0e095a100c25f072e00cc1d383b118e6018439a873109fe0dac4ca80bd077e2f0c38b41db8446088208ac1c7009a1ce441b827704be0ff41f181db0556045434f896f165a08f40934115809a1ce441b81150402213208ac1c7009a1ce441b82ab04ee0ff44b78b2d024e03d407b80fb039a1a8c08a80e283b709dc05f80f503b5080613b81cb92de1262074c04d0e720ff441b827701d227341d2818b00e6072c62540e98e72211c41b82770fc601760198a3e809b071c026885700521ce441b827700ba2164160882f13de213202ec3fd00522d5402e825d10b2210c417832907b101360e3804d01de27341d2818b00e6312c07a82010e7620ec59685c7169e03a41ca82cd10820eb44274201874a27340c58073189603d413782d7071e09ec100882b04ee0a92100c72f051e1c82026c1c70e72013442b408b865210340fe81ac809b20dc14c82cf05760aa402e87e3108620bc42c808b0099017613781e317ce14745ce820100ba1512154c26f170212cc25782a8859f09dc1d3884913de20b4160c21302210aee13b88510fc206bc0b182b183fa17d2154c27713fe0cfc2a2802b08ca0e8407a82a5854a2cb214cc579014621341d38846851f1cf41e987350e5a29340b2424f8416049a121cb3501620baa108c35b0819071e0e383e30e720ff410886a9107209dc12f896f165a049c10f823d841604565a78114843f097c1544211838e1ce41fe83e30d4e20dc13b825f02d706141d98b35165a049c1058b4f0b8617dc336816b05e5082e0248439023d07f61fe8b3503eb19bc18341c7838e07a642a83af1099077e5d181ae838f215c1c7831a8387026406641a784ce070a0cfc0a916e202041694195917a0ebc1d688c08273234446c813911cd03a61e1884481a7303407480d317e1064e1a3821e831b0d6c63f415187f2054448740518bb601420c0c35f006d05e612d81a680bf09741f2805f031a0c9c5d2415f84ba0f941054153987e30842a4854303ce2eca09cc3f1030104de20486090a2e07f2094c281025103761f8830080ef01dc47040c58512146405cc103182d01de4428077001a24e203bc07703ae096437082930bee09fc06e407780ee031405c412b850e1082062c0770f5e04aa05cc7af04b20a4c2fa866f166a17dc2a580ab12761e1c5ea8b9b036e2ff4024845b018901de03b81d50dc201dc05c812b84b204aa05cc1d501b901de12c80b9052601dc5f540b984ee1e1a03bc0b904b20a4c2fb8665059e096414985f5166a146409b8bd70f0e247c202812501ea07344958bf500ee07d205cc0b903aa13f406ec25901b902e627e8137001a02e42c0807717ae2b4a05cc4fd0f0e161412c828f0bea2cd405c8585123e04e421981cc82731e1c495812f82ea22b2095cc2305250376429812f0f0d02ee2a781d505d22d1c05380ba801b04dc5aa800c810f0a4c1f482670bea17dc59a8b4f167a2e6c635811f0092021c04180dc821f09bc4e1410180de18ea07fc0a51879035e0f480e701ad003600688e081cb0d8c186840905ba0ddc28f81fc81830d7c1e8407782a62f94060404780ee0d7c066400d8f0e0404456800d1276011c48883f5103a03fc44289b513de12bc259892b01ca089411189370f9a0cfc4ff8545090a00aa072c81d001a0404456893b01fe22144f7892b071e247c1f4840704f20a6412d870715920f5407885f501ea03ec07b8087010619bc0db84ff0742039433a40ff843a03fc495840704b61c1c56483d50bea17dc07d866f02562d3c2f181b7032a064c5da81390676247a080c299008e24441fa81c70f0e011c4888299001a24ec40e88850726096c0808937080e0a1c46d8a6f07aa17d426280f50842067c087823d02be090c0154101880e140c60a83d5125617d42fb80f50cde2d3c0db8bb509fe247c10883a0801b0a6440e825b008e244400688ad0f0e0fd4158827311b604ec49b85f50bee2cd45a78499125607ec080888503be247a006c787008e244414c8277027624dc40e825b049e2214115828d0bee17e45a785d7176a247c0aa87cd17ae00340bc42b1843a0894442860d126d0a663c3881d10a609d410c865f10a501460ee8050849f0fd40e3424189fe0c1211bc57917f60b5c2af823d04762e7c257806b005615c42308540842329ac5bc420f82ea22c20feca6b06e507ee5c284af096607f41bb410188120d8c0fd80d9023e0ef409280f50201) (q (ReplayFast.packedGroup 6 0x153c07780ff031506b639583af0e4d0566058876482270ebc3c540b180360ff4058880b03e6044c0aa80f502b2055c0d68b2d166a189c0f3810d01a60f940be840d09160d5c2c841e781de0e3c166803302fa15f432b41ad87ca006c405815703e605540d6810d01a60ff40f38205878a10320d6c80b03e603d41fe8205035a1032102c2cd078907ee0aa880a83e701cc625416b8cc619ac59a829702d5062e2bf828b07060e040c5844d07960f5c1b28987040e00b410a8576816302c4405801a82e30f8c13b83fd0432050c0b841af8bea17dc5a7814282d704940a1cb350a96049c096820a8163006c0778073035e03fc0aa8143016209dc51f816b0be902c613b81f30161050e1f283fd0286079c2068357032a045c07a81fb03fa198c59a812504fa225c1d7889c83fb09a42ff82f5118d07ee46e83af11d5079e3138b351136126446c41438ffe0ebc3fd40ff83ae03bc6278b75030e050c4e682030afe09140f381e5028a00b403880ff085106be039801b01de0e3c0aa811701ea06bc13b8b2d166a08640f9cb350bea25bc412815b0fe906be00d81ad06c60ff407783e5081a2fc41e241ad87fa189c59a8b2d024a09f444d4119875e207a056c4110ee1022e44f804d93de0e9c46b401b809a1ca400d808b023202b20bfc3a713de1fc2095c817074e206a018c27707fa189c3148b35169e049459780f501b2045c039803081ef1fe41d387fa815b006c056804d0ffa208c3f9825d04ee06b2071c07313cd022e026881f07662042026c04d0036022c08c80ad01c603dc09581418eee0e9c3bf412b86fe04ac3188770825704ac3b640f787621dda071c04d0ec9022e02680f6810f0ebc3bf404d8282038c00d817f015a0134453808b124d013605683fd074e01340458086815b09bc2a780ad0221021e13b825b0d72021a0d6c1ad034f0ff41f28329081a09dc0fe404d85fa24cc095804d122905fe0a0825b01c60ff400d826f0a9e05fc491892705de0ed41768b2d11ee229c07a8075015a045a0bfc14101c6006c137854f07662504045817f1165022e1f2827704b60ff4045414191a20f941fe801b07360e9c1d888d9117e04ac09fc13f118d04ae4ff826f03e62e04257833f06221512071c01b0232038c13b812b12460ebc48b82f903f6229c4d0890a82570f9400d811907fa0ecc1d3892f03f6244c1968b4f0c520d4a08cc28b0af2183409d82350782272c2ba40e387ca0a2c1fe801b073615e4306813b046a18941e083c50aea10340168629089e2d3c0d382048037006c39480e30036046415588108233006c3fe40e380362082019c9ff0a2e18240168ab50a89006e00d878d00361ddc00d80e307660e9c3c5812b0ec600cc08c8a3e825708f401982430ec9038e3bb80f7074e0ec43bf82210ed9006e1f2812b0036050449283a704ce0ff44738931128609dc11e88b50652038c206412b803605040d788d104ee086449381a30256229a0d7c3a7076206bc0f18287047a23644998277084208620d7c033003a0e5c15681af0afa231c45f88e911360d7c0db8bfd167a2e6c106834f15fd05060a08925074e0ec44838221126105060a0827704322cd459680f5017e090402e89170932229a120c5170c1208841d084d1180e08fe1098116828323441d383b1117e088446c401b8036050411f824b073609dc10c89410cde068c0db82411165092e1d988d10466249a00dc01b047f08fc49183a7125d08fe1d983af122d006e17c8141003622cc074c3b3114d006e13383fd03de09f41cd8219166a0494093801b00ba248a00dc01b076617dc37480e88257078c095423d8a3a0c12110c9ff0a2e1824326802c83a70e9c1d78812837f1f1c1d987dc82f724743ba83a7075e27bc45441698cea08f40b440ad82ba05ec056417f82ba05ec0568b3282f7046c11f414f82f6074c267817f00d61512018c2050062053c61282210a8905860b080ac82ef1544145895504da075404c817703fe0b1a0bbc26d0332075404c80a5028e06fc12a8177002d090e1bf8a3e833b10f418b848f088e0f42052c19d014a0c74048807e82ef029c0bb423d88de0e8211cc26f05ad013e02780cc846b15e4181411f84ce0f9408f414783aa066413681468443108c20f852a83bb02bc48a4141927e0ecc492410f899a1e3a07dc25d07fa09d41dd82190bee00cc59a8b4f049e2cb202fc3e106650146136829b0c5100a65d4801d84d60072004c0fb00c2014446c877f04ea0ff4087890f07c2002402f893080131bdc12e81a5103200a44998509001204843e48081077d043e08781eb1261043e13a826f16aa032c5c088191266064412d83bb0a9a17d42fb85ef0bb6077408740a386b21ef2028c06101f60144051814104ea087e12e82bd02c60a4c06c80430403090c2fa416b966a02c6058811682831dc413a83e106b20fe463c405180c203ec0518063014601443c682cd02821dda028c25d04ea09bc5aa80cb17021ca43c78a3f057a06442a685f701b2014411c40a38eca0ff40b588c70146239c32f80048147231c051823511d105ae3b2816b1752239c13583e50b8e2d3c33281390b12156a0b5c0cb02a302bc47441418066186a051c579014503ee03080fb07fa0a040a088d9125e1bdc1f2825d02a205ac498415187ca24bc1d983b5122e23f413d83ab1156) (ReplayFast.packedGroup 6 0x2bc41f40ad80ea0d7c157830f0aa20d8c2048ab301820b2c073805b8236016a003c0b9000e00e204bc3d501ea08fa026cb2b02c500e613b821e800f02e41fe802d00360f9400387ed007220840c082e10422201201cc01b0fda0294072882301be017440c87f301820cc440283b5103d001e05280b9005a034c01c80e5000e025c49881810099025e14583f106c61024065858118b615cc267819b056e0df2026c8fd07ca0ff40858930800f029406983af02ea001c0c08325127e22d404b85190159001e0ba83ad07ca02941fe8907009a22841708519018a1034056815d06ae03b400340e5846e03940258075055e0d7c5fa830e8097013449783b511f900e6052804b01f600e40c080c11261042e170821081f700c401cc04b014a034c01c88fd12120d8c02e88a10216035c0ae80dc8073029406983e506b600e207bc21305bd012e05280d307ca09dc1d783ad01be012c03a82af03020d7c1928317127e020424580f104521f5a025c9090096241a06fc0a500620eb41f282771212017445082b9015a13fc63980f916d60cd4339834907163112069c3e507fa006c0ef840d01a6220c060835b10f1034e1d68879030200c444740cb86c604da060c075055e0d7c559830f0596032205cc02d003603043a48729079e1ce412c83e50c620a4c15e87710bee036405c878d0a9605b425e40b981720b7c3bf40c1805a006c3a4872901821dc41968b4f018718a408a40c187e203043c681810eda0eb43bf836302de030a060c0b90efe0f94072878f01821e2c11583b503060de43b640c180620b7c19880d905ca1d5a05cc3ad00621db2059c28101420d6c1a640b1975220d2016c0b1005a234400d876510e20e7441b40b1805a02c446883e5003602cc5a786290eca0ff410240b381720302058c02d11a200b41f2876507fa006c438839b176a2d7c2dd8b4f11ce2cd4314813b081a23a414281f4813f0da45d4408380ba153412e83e504ee0ff41dd85090bea0af40908b350cde04b406f80db01062cb4093856b0722027c1788be080bb097410b81a70be900b6058802d0166017440840b3816200b402e8277126a09dc59680f502c60af41ad80d905d623da02ec277026900b600d87ed003600b443f8277074e0ecc441888d02960184173805d111d00b600d887f04ba0f9400d802d112102c600d87490eee2ed45a785f70e5202cc058402d805a31ba061c5f70167085c059871d02aa1d5a060cbb50fcd02e6196811f118a038443440b187761ce2056c15d050e02e400b404d875e013202dc3f107ba0c7406e404d875a2412018c07501820abc1af843d09660a82016c27907f6153412e83df057a0a4c1b785f50bc219bc0c9402b82ca236200dc3e5005a07bc00d8009074e1ddc0f7801b00120eb4026802b0062064401683f701de273463b813100b609d412d83bb174a078405885f706ae12940408665171a02b202dc7690ebe06241ca8760809b07bc00d8009006200b41c4802b028227345ba8131094a07843b240318e5200b61f2802d03de006c00483a7075a00c4015828107ee0e24128804d101607cc07a81250b8e2cd433285f50c4e0eec20688e706ae07f445f404d80b60134468405b850231ec48d83bb057a01d42fa80d9166a3162026c3bb16a205c2016c1ef003600ac140802d00120fdc1c4804d00b602fc28c80f5024a0eb459a85f5176e03dc3fb862b1015016e01881ef003600b400483ad074e15f4408880b0cae2012026c03103de006c015828100120fdc026880b0ffa09740f980f504a501361d3838901ee20540e587f080630f940f7801b001200ac0168031074e0eb402d804d04f6044406c8c75169e17dc1dd88d080b709bc11c85790196183411a854907820e1c2ba824518e22e7434a88bb034a23c2026c03104ce07bc00d800900560e9c0c8828107ee01344e6880b16ea07cc09884a501ea04942e385db035101360a5804d112900c60f7801b00120e9c018827b102100c60f7801b00120eb401680310196030c1d587ef13de2022018c1ef003600241d3802d0ffa00c411c8810806300b40f7801b00120fdc1c48031081a0d5c061880b030e07cc0be807303ca0434245805b0629030e1c4817f025500b60f7801b005a044c004402d87ca07bc00d8009075e030c0158281005a0e2406981450a9609a407d8118828b0ebc0a588ea81f70eec2fa812d01f504660ca82ad03022322069c1ef003600241d683af005600b40778807072a0ccc40740c383de006c015802d00122dd425280c301a6078409889cc81a70ebc13d8389032a22741d5842d0931030e0f7801b02320022058c3bb0bba05e2016c1ef003600241c4877503de006c0158009071200b40a588ce805b07bc00d81d30011006e00d80b1101627340a280ef18ee080c06181e703e605540ab810d01a605f424586570a8a15f425f806b0a1e00b425140c3901603bc13d838f018607cc0ab89288163006c0fd80b081ff0ebc3c140b1816203fc043878a81ff062c07f83e50162006c077836302b21e44156877307e22acc0b783f9031a1dba0acc0ff02b202c42c081ad044e1d5c0ac801b06c6062c05880ef04e609345f88770835b075c4b587568317056400d80b101de07ec1fc825d15961c8c0d68ac906c617ec5f885f307b21c9207fc01b071e2dd4627826f07e6)))) (q (q (ReplayFast.packedGroup 6 0x75406b842b00a600d2028c01f000e008402880010e9101462bf8c4f0e91007e3b283e504560ecc028805f0b02018400f877b06461d4a023c1d500ea026405281130232011a00fc05100be16040308013010e02b400f406197560bfc07f405f80a20f940a2878e80a3001c010819903aa0b44028802f003f1d5c00f811480a315fc0038271076608ac13181ef004206640ea801307ca1e3c3bb82790a060f340c183f301e21dfc3ab80d916de020417d81551641013e489893f006e2d7c4914021809e04dc09580510042004c003805f12260e9c04c892301de0cba027c021111a008403088e500a2008400983e5000e02840278ba900be317c49f85c712260d5c5a784b7176a30ac157892280c3008442a405180421e2a016c2630c5217f4317402180420144016806100c621c204bc0cd013a2ce2044c3b30e8501460848021812e026c00980210766098c00380af03b2014404488d080a30a04009807507ca044c02881528113028404440af876601d402588d1015e0ebc065835f015a00dc46e40cb87fa0f9406f83c516ce2d4a057c00716aa01d402580ca8137004c04b807501360ecc4238097106e004c03a800703b2044c01c409b906e012e13b804a812f004c39c876507661ddc1f2827502e617dc5a7806501b217ec2f9822b01e2020419781148043038c0108061075e04ac05788908043038c07d809711d2038c07d83af012e15fc00380fb07ca008404d810b878a0b6c2668836812f098c1fe801300ea08ac04b40e381c604263a483af0011038e084876501c610d43c640e381c604261e9876b05061cba071c57f000e026c1f280e307f20f1420686270cde1dac2b684cd0e5d038e0b985fb0be60452010c0af0d42008441d404b84560922024c74d04661d3a016c3af0255004e00989050026012401681090eda012c45f83fd07ca097413b8907076604840b58b3509b62cb429d84510285012e3b688bf0766098c003828b0332075413b822b0112012c124809d01c50426016801300921db41fe8007033207541f2802f00020b44021840d0c5e16741d488db117d02261fe827708a901260098905002601241d7812b10f10126009883f117e0124028c28104c60ff411580a10c59013e12e828107fa2ea405085c704fe18b2025c265075e23ec171890080931db4009c01300920ed41fc804b11ca013c00383f903aa0f94446893f00a20842027c3e5021624fa025c3b50026012c0228007009200b41fc819903aa0f94138800105a202241b08211069a18a404e8b4f17161344027808118d60b64439404f8332075402781b88097001c024802d005e16045d5804a808b09f413b889c802700b40038049076a0d6c1fc81d507ca103431480130e9600040844013805a01241da800707f20f941ad840d0c5e16743b383b1042e1d640178155008a160424a8013058a2de458f415190e2056c43040b3918e0e14468404980920ed41f280b310a901261da878a808b1e041718778805b00b4484802d120a15fc0168045000e0f9445f876d04ba0f3411982791142241c05d8048808b00b4484802d120a00b45b1857f000e01141d7812b00930ebc36888bf10f200840248907013623ca022c76d005b00b4022414787f60f940d5402d805a0ed400383fb07ca23943c5825d0422189c1948899116505163b282330f1904fe05d8748805b00b4022c3b5128100b61da88e507ca1e2c016835b0089036e5a988e681130d74489404985da0f941d7825d07f615341158c1501e2060c1ea862d0bea021404480db00922f8409682f0808b098c1f280448277001c0cc85e7113208ec55488eb116e09740d341098f22260c3a541058f26260c3a7402d805a0182020c96f048d00062a881d5051602544aa80410856129425a81bb00022d1202dc55108120d8c0e681050212016c06e40fb84ee03ea04ac095028d04e61c48008826f07bc0e3413580c2209a098c1a1000d04ae0f780088243097c0c2411f880e0bba08dc3e706f500862f58020823301d415780c1061e070418b411386be0abc0ce408b8116237a088cb370ab613d4468410d90e60ebc436410791aa0ecc475410390d60ecc43940fb850a0a0441e40ed80c22ed441940e781ce08c206bc10301ad039e5a7827f176a1dea072c35b0eee0cbc3b640df91960ccc41d40d3815e20c2041c83d0166230a016c2830835006e2078740800f001c00d8083005a20dc065c05f118d00b6041801b000e00b441b803107ca236405c80ad016622fa05cc151106d02463138b35175220da041c01b07fa001c01683e50ffa04fc1f2836d014a00c446c80c1117e0d6c2068629169e04e419d811e80630eb445f80310302239a02ec107022d006e3b28007805a02e400383e500361f8c02e882301060ccc406408387ca020c40c80ad01662012041c3af075a207c40282370302208202ec0af0fc5006e01680b9000e006c02e80910296020a048c0cb01a60244056814b1099034e1da814b07ca0ff4030885506b608dc20682e110ad032e1d68389012206040a581e9046e215a048c14b107d017602e8083034a0772041c843082e0cb202ec3f10196020c02e80c1055e0d7c048831d0679017606580c5076a0172041c84d1106020c499405d8296018442a884d10b20cc402e882e81970eb40628181029600c442b40c59212) (ReplayFast.packedGroup 6 0x3040b1835700260096039803c802702941b180cd014e037406483a2800b011400a800100120014012857d005e195c021400587fa0f9420680130009009613b80f6802b002401b840b000e00fc04c804503aa02940ff857d002a0d5c012807502320332012c40b000e02640ea81ff002a0d5c5bc804700e60554012890911fa27bc4504047807a0002022c007007e0264004827702c60af402280d9065d0116004802186b6031200ac00701320c8413b825d07fa0f940988c5f081a02743138629166a2d3c5968c6b165e03d403d80d90046023408b82eb0b5216bc036806f018e005400186490126275420c841501560d9c03384ad149d0016003819903aa09dc1fe83e518be103404e86270c522cd45a78b2d18d62cbc07a808101b2045c175807300da01bc0be802118ee01fc00b80d7000a223a01fc039001100de0038271174212dc01c402f808601d413b800703aa0924051802f04460d6445281b110f9004e0038271174212dc3138629166a2d3c5968b2f01ea03641c1811705d60402004c00700260754004401f86b622fa009c7650012007c01b800703320b443c68099007e01d41af80cd002605043a4809506d610aa01fc3f9000e0f94079840d0c522aa413687490c5e16740738628806f001c0cc82d10f1a0f940c080f300d200b61f880a501322d3c3328aa909e205bc0da8367033e015c0ab89a4803f001c0048001003e00b408a8629155209b43bb8b5f0e9100b601680c30aae001c0cc8b4f155213c459781b3036a03641c18c770566015c24586570a8a15f4035856f094500b60618021800e2d3c278800b165d007e00f878d0002001c03e825d022a1ddc314862f169e16745da813f06fe1d5c14882230e3a00443a4401f803e1e340038271174212941f9830900ea06641f281150c5218bc5a786150b3a31ac597808101b206e41c18381007e0a9c1b38365085601c417480cd048a1d5c1ab8c3f042e0cac3a0401f803e1ddc1d8876c803f010c003819907ca1e3400d83f901b22a1a00dc27103f20e0a005cb8909d10026004876507f2001c000800b02ce1ce40af80f300261e343a4818102720502009c78d16be06043bb400b87f20f9439c82750ee20d6463c40098eca0fe4003800b01320f941e98739021e1e3c636856d0ce62d3c0098b2f0e92002406c83a701c9004e39c810f0f1e02d45aa878c80171d941f28739021e1e3c63683590ee1001612e862f005a167410b829104521eb2000c01f0002001c0108013000a002c190835f02ee00da005c0011656000447281630035001600f8001000e00840ea801300ea0014190809906be029402380cd014e00dc04a800b002e0dac0bd892e806f013c44640058002006c026801f0002006c1fe80070042075446488eb11da0014207813b0c5100be13b82290491007e00f8007004206640ea82d10002006c02283fd07ca2cac20688e50036189c59a83fd024a03d43148b4f002601d44f58b2e803f001c010819903aa0b44000801b07ca00bc14382e9165602740a38c5f11d9000600d83fd000e00840ea83e50002007c024803704da05dc1e2840d0c522aa447340378002012c024801b0026239c1d9805106be00dc468405187fa0f941e2840d0c5218bc332859d16a60542025c0490042001c000801b03aa004c005858100960d7c023834315e1012e43883e507fa0f1420686290cca036a024c01b000e00840ea801300ea09dc1248225045a012c029801300ea006c003802103aa0122025c01300ea006c003802103aa09dc124822d009600041fe81550016023c10487a4803f000400f805111d2006c1f2801f0002014444d827d000e00840ea801300ea141419a80f9013a0d5c0e183c480a3006c003802103aa004c03a83e504ee012c1248225045a0144029c0110f550146431823310c9007e000801b000e00840cc81d5002601d414381550016007c0288113078a0ff41f2840d028e18a443b8b5911dd014619b8051076621aa028c3e5084a041a00fc3e504ee012c124822d0f4e08cc3d240018036001c010819903aa0f9413882d1003e0a2c000802f00a20f14029885b021a09f403c8409071a07b417b834c80a7006c1f283fd0042001c00f81d503320b4402883c5081a18a430a8b4f005e000413883b305b2019404080d903fe110c16380d5016501460038021003e00bc00981d50002006c03a804984ee012c124822510c1007e003802103320754168804900360ff41f2801f078a1034313866f11361794474401f802601d400d80070042075413b8249044a012400f80e88093007c024801b07fa001c01081d5002601d40aa80bb05d20274081825d04ee0924093822d023e06fa024c0070042075400d801300ea0ecc02588d1003f001c13883f306e9006e3c58765003e001c01081d50092006c044826d001601440ad85f71552318a028c3b30ea5002e136819903aa00d400582c300a5006e00f8007004206640ea82d100a200bc000801b03ee1cfa028c049003e001c010813f04ba1d5c1e6822e8093007c003802103320754009807500a201242a8828b00be018404a80ef12aa10ac0758059022d01863a6873f0302056c5d1801a80bf012400382e300be0ebc3a24049800e07541f2804904da017c030815b0eba08cc3ad40618bea17dc3378aa9020a17943ad405f812a)) (q (ReplayFast.packedGroup 6 0x1474171831e8027001401581e3004609dc01a80270026003c5cd81b701ea13fc5c9823b031e0a8a013c02b0ce619bc0134035806a00aa009c0050056078c17c8023004a09dc00980bf01ea0f6c01ac5c7166a009e0c7821904da0082009c02b00460be40128401000a07bc00b802706da004c116800b02aa00d201dc5bb00732cd4016403783aa008c0158005006b07ac00f400d801a1522013c02304ee002400e811b004d00c620283d4805f008c0128019000a076c0054011805e005400880350016088c00c402f842e08a400c8155001500b65d4801e80570024013400180023062014c00100ed009e0008938804b0004495402380021e1a010c0011039007e0008852803b000448f4019800222b200bc001126d003e000893a801b003c2a1400b80021f32003c00100062382002c00111c1000e000800d12720004002801712561e1c000888502ea22b400180010802221412f80770a320a2400381550f9a08a41ea830b0891001e0008885013e214a001c001110a04bc000881d110a01dc003814b10a6055400187cc800f0004003400580020034002800b111224f449082590a122ed2005c001000a001e4428b5f123d0016000800d127200040028017001a24442be81810032240a002c001002e003449c80010f5e007400284fd000e222c496820f0f11001e2a583ed04ba100c156801f0cf603c40c1829114de009c2de8bcb010a07c42fa845b099a12a425384eb0bde04b40cb400580021ebc002888b125a1e2400087d304520c64200854b07da097414883d50bea0e2c2f0400580021ebc12e80770806002c33d856d099a001c002884a800f00043d782ad0f0e09740038148800b000433d8bcb0ada116c2a583ed04ba1cdc3cd86a50452131c07882910b7a0f5404285f7053e03f4002400b80020ab420180d707da0db403b88810e8e1fac0b5800b16e204d42528bd30b76057450180bd01b206f402b8382803b000412e800d003a0084445892d0f120afc458402180021ebc201801f0cf62f2c27f831e803f0004440874713de217a00ec001127600043d78403002a19ec2b681551831006e33a8ade800f000413f82290b8e1e64047809d000d002e1f5854b08020c644cd86730cee19e42c585990b96002a00bc001126e0004004893905fe00560008884802709dc1f7825d11b606bc1ea400b87fe04a426680a106a90026000800c800f101426b4005969e098c03280ab0539000e01d87a88003002c003800503320754001800900020264168801300ea0d7c066809d002a05dc47388d116be21c200ac8e711d22cf400e88d08003002c003800503aa000c00483fd07ca0f1420686290cca0004473826b155209b4088887080030004009807500120ff41f28003078a10343148b4f0016001c002819903aa09c403e801506e202540d8889b011601e44ff836b01ea10ac08b80d9023a020412a8443062605840a6401580120ff41f28003078a10343148b4f0c4e19bc0058007000a2264468889b176a00ac067801110e1004e00181330017001c005801301320c92009c00b0002001c002819903aa000c00483fd07ca004c1e2840d0c522d3c55484f1140608ec13681b501b2051c63b838311d20acc50e848b029e15140e884a300d5004e00188e700120ff41f28003078a10343148615169e0014000800704e201f45d084a50026233419582a7074a0e0c1a088768027001c1388ba1000a00241fe83e5081a189c3378b35001606640ea8003050a03e40a38899173613fc122889b01ea10fc01583a105920532005c007000a0754001800907fa0f940058013005a18a400f840c8027001c002819903aa002c168800311cd002e003800503aa000c00483fd07ca0f1c2068629169e002c00483fd07ca000c1e3840d0c522d3c003800503aa239c0be819907ca006c06c806510e10016009800500060024000801511ce20dc01488d0802b001c0b380b88027001c0028099064a0004004800500060f94009808300b6000c01888d88027001c5aa856901a615f400c4005800600141e2800300120ff41f2840d0c4e18a459a8b4f002500160028003001200041f28007002a008406f83c5000201d4001800907fa0f94003840d0c4e18a459a8b4f140602a406c808118ee0e0c15a88e9002e226c03c849901ea0734058401781ae045c02e80f5002e0154091809d00fd008613882d711d10056001800907ca0a14085400b89e2002c5014013975203b2002c00907fa0f9400183c701221032001c00904ee00040038005007202640b3800302ee058c1ab80130b8e2d3c597896f01b20d5c00a8a71124a03844474013851606640ea827707fa2cb409380f5013a004c5c5401586b6241a001c00700020014004803902ce0c8413b825d07fa0f9409882bd052617d42fb8b35169e2cb40938c6b004601ec04685a9000602ac2a58ba90d55004e066807300da086c4f34005801209dc12e83fd000e001400981d5033200fc04c82d10afa058c1ab801500ea025a00ac00703aa058c1ab800101320054012827707fa010200ac00703aa06641688163014a026400381d504ba0ff4000891b06620054039806d00de09840b4401586ae09dc04b40138012004c13b825d057a0a4c06c8200802700240108162800b00240008007002a01140ea8199000a026405282d10afa) (q (ReplayFast.packedGroup 3 0x4600380190bea17dc59a8b4f0932280c01280d90065003e00280070032005c2c0896a801b001400680230006005401d80070032007c0158a030152036404083b70042064401680a10391003600380190016088c591895100360d445704003800a07bc015800107de000c01180d116be005c00e81cd01ea001c00c821d0056097c0184001801e000400f80090afa00ac002825f0046001c00c82ed07de260400b81a316e2003401084a5167e00dc05b85f50021000600080a10045000600081c5001e00242be84d9080604f45778037004100060e28000800f00ac0048023000a09dc009801516be10d4003801d002e) (ReplayFast.packedGroup 2 0x380190002000c004802b005200dc0108269000a09cc006801f03ae008c0058223039e0a34008858118b600ba006c023000600dc0e28021000e0064002827300720862001c007003200141398009001e000c00a800d000200ac12f80230526))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20112 : (runProg 6 (evenMask 217) (s20112,get4 s20112 0) p20112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s20112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5462 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z6484 u24 24) u122 122),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u45 Z2395 45),Z3632⟩,⟨⟨Z247,(R Z5638 u112 112),Z247,Z247⟩,⟨(R u29 Z1567 29),(R Z6712 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2654 u56 56),(R Z4228 u79 79)⟩,⟨⟨(R Z536 u12 12),Z5777,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1850,(R (R Z7724 u92 92) u122 122),Z1850,Z1850⟩,Z3000,Z4687⟩,⟨⟨(R u83 Z1021 83),Z6038,(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R (R Z2185 u108 108) u122 122),(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z5300 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5504 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1417,(R (R Z6524 u92 92) u122 122),Z1417,Z1417⟩,(R u113 Z2507 113),Z3739⟩,⟨⟨(R u39 Z320 39),(R (R Z5668 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6853 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113),(R Z4377 u96 96)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5845 u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1924,Z7789,Z1924,Z1924⟩,Z3042,(R Z5208 u79 79)⟩,⟨⟨Z1095,Z6150,Z1095,Z1095⟩,(R Z2239 u108 108),Z3352,(R Z5347 u112 112)⟩⟩,⟨⟨⟨Z88,Z5549,Z88,Z88⟩,⟨(R u93 Z1487 93),Z6584,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),Z3797⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5714 u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1763,Z7311,Z1763,Z1763⟩,Z2785,(R Z4531 u96 96)⟩,⟨⟨Z920,(R (R Z5870 u56 56) u120 120),Z920,Z920⟩,Z1974,(R (R Z3099 u108 108) u122 122),(R Z5238 u79 79)⟩,⟨⟨Z1146,Z6272,Z1146,Z1146⟩,(R u109 Z2313 109),Z3456,Z5397⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5594 u56 56) u120 120),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1505 29),Z6668,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨(R u14 Z478 14),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1825,(R (R Z7639 u24 24) u92 92),Z1825,Z1825⟩,(R u49 Z2908 49),Z4596⟩,⟨⟨(R u83 Z981 83),Z6000,(R u83 Z981 83),(R u83 Z981 83)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z3206 u122 122),(R (R Z5259 u79 79) u96 96)⟩,⟨⟨Z1278,(R Z6400 u64 64),Z1278,Z1278⟩,(R u45 Z2331 45),Z3559,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z6490 u24 24) u64 64),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u109 Z2420 109),Z3639⟩,⟨⟨(R u14 Z265 14),(R Z5645 u112 112),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1592 93),(R (R Z6818 u24 24) u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2669,(R Z4244 u79 79)⟩,⟨⟨(R u76 Z547 76),(R (R Z5785 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1860,(R (R (R Z7731 u64 64) u92 92) u122 122),Z1860,Z1860⟩,Z3018,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩,⟨⟨Z1028,Z6072,Z1028,Z1028⟩,Z2189,Z3320,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5517 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1424,Z6536,Z1424,Z1424⟩,(R u113 Z2513 113),Z3759⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5690,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1733,Z6876,Z1733,Z1733⟩,Z2751,Z4409⟩,⟨⟨(R Z750 u13 13),Z5851,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1943,(R Z7846 u122 122),Z1943,Z1943⟩,Z3049,(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1117 u24 24),(R Z6186 u24 24),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u44 Z2244 44),Z3372,(R Z5358 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5571,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1492 93),(R Z6600 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2551 113),Z3816⟩,⟨⟨(R u72 Z398 72),(R Z5722 u96 96),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1799,Z7390,Z1799,Z1799⟩,Z2802,(R Z4547 u96 96)⟩,⟨⟨Z927,Z5960,Z927,Z927⟩,(R u39 Z1981 39),(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨⟨(R (R Z1169 u19 19) u24 24),Z6288,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,(R u109 Z2317 109),Z3464,(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5599 u96 96),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1509 29),Z6676,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),Z3877⟩,⟨⟨Z495,(R (R (R Z5749 u56 56) u96 96) u120 120),Z495,Z495⟩,⟨(R u44 Z1829 44),(R Z7652 u24 24),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2952,(R (R Z4657 u56 56) u120 120)⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z6012,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,(R u109 Z2121 109),Z3211,(R (R Z5266 u79 79) u96 96)⟩,⟨⟨(R u93 Z1292 93),(R Z6456 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 (R u14 Z2336 14) 45),Z3575,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5490 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1382 u19 19),(R Z6500 u92 92),(R Z1382 u19 19),(R Z1382 u19 19)⟩,(R u49 Z2492 49),Z3647⟩,⟨⟨(R u72 Z277 72),(R (R Z5649 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6830 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2677 u120 120),Z4261⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1867,(R Z7738 u122 122),Z1867,Z1867⟩,Z3028,(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R Z6100 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u44 Z2199 44),Z3326,(R Z5310 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5532 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1468 29),Z6556,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2522,Z3765⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5701 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1751,(R (R Z6991 u64 64) u92 92),Z1751,Z1751⟩,Z2769,Z4463⟩,⟨⟨Z883,(R (R Z5858 u56 56) u120 120),Z883,Z883⟩,Z1962,(R u44 Z3060 44),(R Z5225 u79 79)⟩,⟨⟨Z1134,(R Z6224 u122 122),Z1134,Z1134⟩,(R u44 Z2253 44),Z3382,(R (R (R Z5369 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5576,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1496 93),Z6612,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),Z3847⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1814 u103 103),(R (R Z7519 u92 92) u122 122),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2831,(R (R Z4573 u56 56) u120 120)⟩,⟨⟨(R Z933 u81 81),(R Z5982 u24 24),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u39 Z1996 39),(R u109 (R u93 Z3147 93) 109),(R (R Z5247 u79 79) u96 96)⟩,⟨⟨(R u83 Z1193 83),Z6362,(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u109 Z2321 109),Z3493,(R Z5410 u112 112)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1535 93),Z6684,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 (R u83 Z2617 83) 113),Z3881⟩,⟨⟨Z505,Z5754,Z505,Z505⟩,⟨(R u44 Z1833 44),(R (R (R Z7686 u24 24) u64 64) u122 122),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2962,Z4664⟩,⟨⟨Z1004,(R Z6020 u122 122),Z1004,Z1004⟩,(R u44 Z2150 44),Z3259,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨⟨Z1317,(R Z6464 u24 24),Z1317,Z1317⟩,(R u109 Z2360 109),Z3591,Z5447⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5495 u56 56) u120 120),Z35,Z35⟩,⟨(R u83 Z1406 83),(R Z6514 u92 92),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u49 Z2501 49),Z3726⟩,⟨⟨(R u72 Z289 72),(R (R Z5658 u96 96) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6840,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2681,(R (R Z4297 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5840,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7761,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3032,(R Z5196 u79 79)⟩,⟨⟨(R u93 Z1070 93),(R Z6124 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2235,Z3335,(R Z5322 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5539 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6568 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨(R u72 Z389 72),(R Z5708 u96 96),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1756,Z7128,Z1756,Z1756⟩,(R Z2781 u120 120),(R (R Z4497 u56 56) u120 120)⟩,⟨⟨Z900,(R (R (R Z5864 u56 56) u112 112) u120 120),Z900,Z900⟩,Z1969,Z3067,(R (R (R Z5231 u56 56) u79 79) u120 120)⟩,⟨⟨Z1142,(R Z6248 u24 24),Z1142,Z1142⟩,(R u44 (R Z2266 u12 12) 44),Z3430,Z5380⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z5583 u56 56) u120 120),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u29 Z1501 29),(R Z6628 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2578 49),Z3855⟩,⟨⟨Z459,(R (R (R Z5739 u56 56) u96 96) u120 120),Z459,Z459⟩,⟨(R u44 Z1820 44),Z7537,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2837 u103 103) u120 120),Z4583⟩,⟨⟨(R u83 Z969 83),Z5990,(R u83 Z969 83),(R u83 Z969 83)⟩,(R u39 Z2032 39),Z3175,(R Z5255 u79 79)⟩,⟨⟨(R u72 Z1239 72),Z6382,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u109 Z2325 109),Z3521,(R (R Z5414 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5613 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1557 29),(R Z6700 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2649 u56 56),Z3885⟩,⟨⟨Z525,Z5771,Z525,Z525⟩,⟨(R u44 Z1838 44),(R (R Z7702 u92 92) u122 122),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2969,(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R (R Z1011 u19 19) u24 24),(R Z6027 u64 64),(R (R Z1011 u19 19) u24 24),(R (R Z1011 u19 19) u24 24)⟩,Z2171,Z3291,(R Z5295 u79 79)⟩,⟨⟨Z1327,(R Z6476 u24 24),Z1327,Z1327⟩,(R u45 (R u39 Z2384 39) 45),Z3617,(R Z5457 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5464,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z6486 u24 24),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u45 (R u39 Z2396 39) 45),Z3633⟩,⟨⟨(R u14 Z255 14),(R (R Z5639 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1568 29),Z6796,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2662,(R Z4232 u79 79)⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1854,(R Z7725 u92 92),Z1854,Z1854⟩,Z3005,Z4688⟩,⟨⟨(R u83 Z1022 83),Z6046,(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R (R Z2186 u108 108) u122 122),Z3317,(R Z5301 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5505 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1418,(R Z6528 u92 92),Z1418,Z1418⟩,(R u113 Z2508 113),Z3741⟩,⟨⟨(R Z321 u8 8),Z5669,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6854,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731,Z4393⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5847 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1936,Z7810,Z1936,Z1936⟩,Z3044,(R Z5210 u79 79)⟩,⟨⟨Z1105,Z6154,Z1105,Z1105⟩,(R Z2240 u108 108),Z3355,(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5555 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1488 93),Z6588,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2531 49),Z3799⟩,⟨⟨(R u72 Z395 72),(R Z5716 u96 96),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1765,Z7318,Z1765,Z1765⟩,(R Z2786 u120 120),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨Z923,(R (R Z5871 u56 56) u120 120),Z923,Z923⟩,Z1975,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z5240 u79 79)⟩,⟨⟨Z1147,Z6278,Z1147,Z1147⟩,(R u109 Z2314 109),Z3458,(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5596,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6671 u64 64),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2603 113),Z3873⟩,⟨⟨(R Z483 u12 12),(R (R Z5744 u96 96) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u44 Z1826 44),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2934 113),Z4615⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z6006,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,(R u109 Z2110 109),(R Z3207 u122 122),(R (R Z5262 u79 79) u96 96)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6450 u24 24) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2332 45),Z3564,(R (R Z5427 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1360,(R (R Z6492 u24 24) u64 64),Z1360,Z1360⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3641⟩,⟨⟨(R u14 Z267 14),(R Z5646 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1594 93),(R Z6819 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2674,(R Z4248 u79 79)⟩,⟨⟨(R u76 Z548 76),(R (R Z5798 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1863,Z7733,Z1863,Z1863⟩,Z3020,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨Z1031,Z6082,Z1031,Z1031⟩,(R u44 Z2193 44),Z3323,(R (R (R Z5307 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5521 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1426,Z6540,Z1426,Z1426⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨(R u72 Z380 72),(R (R Z5694 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1735,(R (R Z6882 u64 64) u122 122),Z1735,Z1735⟩,Z2754,Z4413⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1945,Z3051,(R Z5219 u79 79)⟩,⟨⟨Z1122,Z6196,Z1122,Z1122⟩,(R u44 Z2245 44),Z3373,(R (R Z5359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5572 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1493 93),Z6608,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z5723 u96 96),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1800,(R (R Z7501 u24 24) u92 92),Z1800,Z1800⟩,Z2805,(R Z4551 u96 96)⟩,⟨⟨(R Z930 u81 81),Z5966,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u39 Z1983 39),(R u45 (R u29 Z3115 29) 45),(R Z5244 u79 79)⟩,⟨⟨(R Z1172 u24 24),(R Z6290 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2318 109),Z3465,Z5406⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z5601 u96 96),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6678 u122 122),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 (R u83 Z2614 83) 113),Z3878⟩,⟨⟨(R u76 Z499 76),(R Z5750 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1830,(R (R Z7659 u24 24) u64 64),Z1830,Z1830⟩,Z2953,(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z6014,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,(R u109 Z2122 109),(R Z3234 u64 64),(R (R Z5267 u79 79) u96 96)⟩,⟨⟨(R u93 Z1293 93),(R Z6458 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2337 45),Z3582,(R Z5438 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1383,(R Z6504 u92 92),Z1383,Z1383⟩,(R u49 Z2493 49),Z3649⟩,⟨⟨Z283,(R Z5653 u96 96),Z283,Z283⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6836 u92 92) u122 122),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2678,Z4263⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5811 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1868 u108 108),Z7739,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3029,(R (R Z4719 u56 56) u120 120)⟩,⟨⟨(R u29 Z1050 29),Z6108,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2204,Z3327,(R Z5312 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5535 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1474 29),(R Z6560 u122 122),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2523 49),Z3767⟩,⟨⟨(R u72 Z385 72),(R (R Z5702 u56 56) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1752,Z7029,Z1752,Z1752⟩,Z2777,Z4476⟩,⟨⟨Z894,(R (R Z5859 u56 56) u120 120),Z894,Z894⟩,Z1963,Z3061,(R Z5228 u79 79)⟩,⟨⟨Z1138,(R Z6232 u64 64),Z1138,Z1138⟩,(R u44 Z2254 44),Z3417,Z5373⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1497 93),Z6616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2575,Z3848⟩,⟨⟨(R u65 Z447 65),(R Z5735 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1815,(R (R Z7521 u64 64) u92 92),Z1815,Z1815⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R Z934 u81 81),(R Z5984 u24 24),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u39 Z2001 39),(R u109 (R u93 Z3150 93) 109),(R Z5251 u79 79)⟩,⟨⟨Z1198,Z6366,Z1198,Z1198⟩,(R u109 Z2322 109),Z3495,(R Z5411 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5605 u96 96),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u29 Z1554 29),(R Z6688 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2628,Z3882⟩,⟨⟨(R Z510 u78 78),(R (R Z5757 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1834,(R Z7688 u92 92),Z1834,Z1834⟩,Z2964,Z4671⟩,⟨⟨Z1005,Z6022,Z1005,Z1005⟩,(R u44 Z2151 44),Z3260,(R Z5282 u79 79)⟩,⟨⟨Z1321,(R Z6470 u24 24),Z1321,Z1321⟩,(R u109 Z2361 109),Z3613,(R (R Z5450 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1409 u92 92),(R Z6516 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2502 49),Z3729⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5659 u56 56) u96 96) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2682 49),(R (R Z4299 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5841,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1905 109),Z7770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3033,(R (R Z5197 u79 79) u96 96)⟩,⟨⟨(R u93 Z1076 93),(R Z6126 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2236 u108 108),Z3337,(R Z5335 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5540 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1484 93),Z6572,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2527 49),Z3774⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5710 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1759,Z7165,Z1759,Z1759⟩,(R Z2782 u120 120),(R Z4519 u96 96)⟩,⟨⟨Z901,(R (R (R Z5865 u56 56) u112 112) u120 120),Z901,Z901⟩,Z1971,(R u44 Z3068 44),(R Z5233 u79 79)⟩,⟨⟨Z1143,Z6256,Z1143,Z1143⟩,(R u44 (R Z2268 u12 12) 44),Z3451,Z5383⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5587 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1502 29),Z6656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2586 49),Z3857⟩,⟨⟨(R u14 Z465 14),(R Z5740 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1821,(R Z7538 u64 64),Z1821,Z1821⟩,(R (R Z2838 u103 103) u120 120),Z4587⟩,⟨⟨(R u83 Z971 83),Z5992,(R u83 Z971 83),(R u83 Z971 83)⟩,(R u39 Z2035 39),(R Z3181 u64 64),(R Z5256 u79 79)⟩,⟨⟨(R (R Z1249 u96 96) u120 120),Z6386,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,(R u109 Z2326 109),Z3528,Z5415⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1564 29),(R Z6704 u122 122),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2651 u56 56),Z3886⟩,⟨⟨Z529,Z5772,Z529,Z529⟩,⟨Z1845,(R (R Z7704 u64 64) u92 92),Z1845,Z1845⟩,Z2970,(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R u83 Z1016 83),(R Z6028 u64 64),(R u83 Z1016 83),(R u83 Z1016 83)⟩,Z2180,(R (R Z3311 u112 112) u120 120),(R Z5296 u79 79)⟩,⟨⟨Z1328,(R Z6478 u24 24),Z1328,Z1328⟩,(R u45 Z2385 45),Z3618,(R Z5458 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5469 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z6487 u24 24),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R u45 (R u39 Z2397 39) 45),Z3635⟩,⟨⟨(R u14 Z256 14),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1569 29),Z6797,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2663,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨(R u76 Z542 76),(R (R Z5783 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1856,(R (R Z7726 u64 64) u92 92),Z1856,Z1856⟩,Z3006,Z4691⟩,⟨⟨(R u83 Z1025 83),(R Z6054 u24 24),(R u83 Z1025 83),(R u83 Z1025 83)⟩,(R Z2187 u122 122),Z3318,(R Z5302 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1420,(R (R Z6530 u64 64) u92 92),Z1420,Z1420⟩,(R u113 Z2509 113),Z3756⟩,⟨⟨(R u72 Z329 72),(R (R Z5676 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6855 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,(R Z4401 u112 112)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5848 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1937,Z7835,Z1937,Z1937⟩,Z3046,(R Z5213 u79 79)⟩,⟨⟨Z1114,Z6156,Z1114,Z1114⟩,Z2241,Z3357,Z5350⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5557,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1489 93),Z6596,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),Z3811⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5718 u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u39 Z1770 39),(R (R Z7352 u64 64) u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2787,(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨⟨Z924,Z5956,Z924,Z924⟩,Z1976,(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z5241 u79 79)⟩,⟨⟨Z1148,Z6280,Z1148,Z1148⟩,(R u109 Z2315 109),Z3460,Z5401⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5597,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1507 29),(R Z6672 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2604 113),Z3874⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u44 Z1827 44),(R Z7643 u24 24),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2939 113),Z4651⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z6008,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,(R u109 Z2115 109),Z3208,(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6452 u24 24) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 (R u14 Z2333 14) 45),Z3566,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5477 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1370,(R Z6496 u92 92),Z1370,Z1370⟩,(R (R Z2459 u16 16) u64 64),Z3642⟩,⟨⟨(R Z270 u8 8),(R (R Z5647 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6828 u24 24) u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2675 u120 120),(R Z4252 u79 79)⟩,⟨⟨(R Z564 u79 79),Z5799,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1865 u108 108),Z7735,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3023,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨Z1034,Z6088,Z1034,Z1034⟩,(R u44 Z2197 44),Z3324,(R (R (R Z5308 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1431,Z6548,Z1431,Z1431⟩,(R u113 Z2518 113),Z3763⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1736,(R Z6948 u92 92),Z1736,Z1736⟩,(R Z2757 u56 56),Z4423⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5856 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1956,Z3052,(R Z5223 u79 79)⟩,⟨⟨Z1132,Z6212,Z1132,Z1132⟩,(R u44 Z2247 44),Z3375,Z5361⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5573 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1494 93),Z6610,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R u72 Z402 72),(R Z5724 u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1812 u103 103),(R Z7512 u92 92),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u39 Z2807 39),Z4556⟩,⟨⟨(R Z931 u81 81),Z5968,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u39 Z1984 39),(R u45 (R u29 Z3121 29) 45),(R Z5245 u79 79)⟩,⟨⟨(R u83 Z1180 83),(R Z6354 u24 24),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u109 Z2319 109),Z3467,(R (R (R Z5408 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5602 u96 96),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u93 Z1531 93),(R Z6680 u122 122),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z3879⟩,⟨⟨(R u76 Z500 76),(R Z5751 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1831,(R Z7680 u24 24),Z1831,Z1831⟩,Z2958,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z989,Z6016,Z989,Z989⟩,Z2136,(R Z3235 u64 64),(R (R (R Z5273 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1304 u81 81),(R Z6460 u24 24),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 (R u14 Z2338 14) 45),Z3585,(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1401 83),(R Z6510 u92 92),(R u83 Z1401 83),(R u83 Z1401 83)⟩,(R u49 Z2494 49),Z3672⟩,⟨⟨(R u72 Z285 72),(R Z5656 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6838 u64 64) u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2679 u120 120),Z4265⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5813 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1869 u108 108),(R Z7740 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3030,Z4727⟩,⟨⟨(R u29 Z1051 29),Z6114,(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2209,Z3328,Z5318⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5536 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1476 29),Z6564,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2524 49),Z3769⟩,⟨⟨(R u72 Z386 72),(R (R Z5703 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1753,(R (R Z7107 u24 24) u92 92),Z1753,Z1753⟩,Z2778,Z4487⟩,⟨⟨Z897,Z5861,Z897,Z897⟩,Z1966,(R u44 Z3062 44),(R Z5229 u79 79)⟩,⟨⟨Z1139,Z6238,Z1139,Z1139⟩,(R u44 Z2259 44),Z3424,Z5375⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z5581 u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u93 Z1499 93),(R Z6620 u122 122),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),Z3849⟩,⟨⟨(R u65 Z452 65),(R Z5736 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1817 u103 103),Z7522,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2835 u120 120),Z4579⟩,⟨⟨(R u83 Z967 83),(R Z5986 u92 92),(R u83 Z967 83),(R u83 Z967 83)⟩,(R u39 Z2003 39),(R u109 (R u93 Z3151 93) 109),(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R u72 Z1230 72),Z6368,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u109 Z2323 109),Z3496,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R Z5606 u96 96),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u29 Z1555 29),(R Z6692 u122 122),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2644,Z3883⟩,⟨⟨Z512,Z5768,Z512,Z512⟩,⟨(R u44 Z1835 44),(R (R Z7694 u92 92) u122 122),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2965,(R Z4676 u112 112)⟩,⟨⟨Z1009,Z6024,Z1009,Z1009⟩,(R u44 Z2152 44),Z3261,(R Z5292 u79 79)⟩,⟨⟨Z1322,(R Z6472 u24 24),Z1322,Z1322⟩,(R u109 Z2363 109),Z3614,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1414,(R Z6518 u92 92),Z1414,Z1414⟩,(R u49 Z2505 49),Z3733⟩,⟨⟨Z300,(R Z5660 u96 96),Z300,Z300⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6848,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113),Z4336⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5842,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u109 Z1906 109),(R Z7775 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3035,(R (R (R Z5204 u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1082 93),Z6132,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2237 u108 108),Z3339,Z5342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5541 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1485 93),Z6580,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),Z3793⟩,⟨⟨(R u72 Z391 72),(R Z5711 u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1761,(R Z7204 u92 92),Z1761,Z1761⟩,(R Z2783 u120 120),(R Z4527 u96 96)⟩,⟨⟨Z906,(R Z5868 u112 112),Z906,Z906⟩,Z1972,(R u44 Z3072 44),(R Z5234 u79 79)⟩,⟨⟨Z1144,Z6260,Z1144,Z1144⟩,(R u45 Z2297 45),Z3452,(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z5588,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6660,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2587 49),Z3861⟩,⟨⟨(R u14 Z466 14),(R Z5741 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1822,Z7559,Z1822,Z1822⟩,Z2893,Z4588⟩,⟨⟨(R u83 Z979 83),Z5994,(R u83 Z979 83),(R u83 Z979 83)⟩,Z2041,(R Z3182 u64 64),(R Z5257 u79 79)⟩,⟨⟨Z1254,(R Z6390 u122 122),Z1254,Z1254⟩,(R u109 Z2328 109),Z3531,Z5416⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5621 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1565 29),(R (R Z6707 u64 64) u122 122),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2652,(R Z4197 u79 79)⟩,⟨⟨Z530,(R (R Z5775 u56 56) u120 120),Z530,Z530⟩,⟨Z1847,(R (R Z7709 u92 92) u122 122),Z1847,Z1847⟩,Z2972,Z4683⟩,⟨⟨(R u83 Z1018 83),Z6032,(R u83 Z1018 83),(R u83 Z1018 83)⟩,(R (R Z2183 u108 108) u122 122),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z5297 u79 79)⟩,⟨⟨Z1330,(R Z6480 u24 24),Z1330,Z1330⟩,(R u45 Z2386 45),Z3619,(R (R (R Z5460 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1358 u122 122),(R Z6488 u24 24),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u45 Z2398 45),Z3637⟩,⟨⟨(R u14 Z264 14),(R Z5644 u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1590 93),(R Z6805 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2668,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R u76 Z546 76),(R (R Z5784 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1857,(R (R Z7729 u64 64) u92 92),Z1857,Z1857⟩,Z3012,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨Z1027,(R Z6058 u92 92),Z1027,Z1027⟩,(R (R Z2188 u108 108) u122 122),Z3319,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5516 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1422,(R (R Z6532 u64 64) u92 92),Z1422,Z1422⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨(R u72 Z332 72),(R (R Z5689 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1712,(R Z6862 u64 64),Z1712,Z1712⟩,Z2742,(R (R Z4405 u56 56) u120 120)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5849 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1940,Z7844,Z1940,Z1940⟩,Z3047,(R Z5216 u79 79)⟩,⟨⟨(R Z1116 u24 24),(R Z6160 u122 122),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u44 Z2243 44),Z3359,Z5351⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5568 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1491 93),(R Z6599 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3813⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1789,Z7354,Z1789,Z1789⟩,(R u39 Z2801 39),(R Z4543 u96 96)⟩,⟨⟨Z926,Z5958,Z926,Z926⟩,(R u39 Z1980 39),(R (R Z3103 u92 92) u108 108),(R (R Z5242 u79 79) u112 112)⟩,⟨⟨Z1164,(R Z6284 u122 122),Z1164,Z1164⟩,(R u109 Z2316 109),Z3462,Z5402⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5598 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6674,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 (R u83 Z2605 83) 113),Z3875⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1828,(R Z7644 u24 24),Z1828,Z1828⟩,(R Z2942 u122 122),Z4652⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z6010,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,(R u109 Z2116 109),(R Z3209 u122 122),(R (R Z5265 u79 79) u96 96)⟩,⟨⟨(R u93 Z1287 93),(R Z6454 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2335 45),Z3572,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5478,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1376,(R Z6498 u92 92),Z1376,Z1376⟩,(R u49 Z2490 49),Z3644⟩,⟨⟨(R u72 Z276 72),(R (R Z5648 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6829 u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2676 u120 120),Z4257⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5803 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1866 u108 108),Z7737,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3026,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R Z1041 u92 92),(R Z6092 u122 122),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u44 Z2198 44),Z3325,(R (R (R Z5309 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5528 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1437 u12 12),Z6552,(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 (R Z2521 u81 81) 113),Z3764⟩,⟨⟨(R u72 Z382 72),(R Z5699 u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1749,(R (R Z6989 u92 92) u122 122),Z1749,Z1749⟩,Z2768,(R Z4427 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5857 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1957,(R u44 Z3055 44),(R (R Z5224 u79 79) u96 96)⟩,⟨⟨Z1133,Z6216,Z1133,Z1133⟩,(R u44 Z2248 44),Z3378,(R (R Z5368 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z5575,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u93 Z1495 93),Z6611,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2555 113),Z3843⟩,⟨⟨(R u1 Z408 1),(R Z5732 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1813 u103 103),(R Z7513 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2828,Z4563⟩,⟨⟨(R Z932 u81 81),Z5974,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u39 Z1987 39),(R u109 (R u93 Z3141 93) 109),(R Z5246 u79 79)⟩,⟨⟨(R u83 Z1181 83),(R Z6358 u92 92),(R u83 Z1181 83),(R u83 Z1181 83)⟩,(R u109 Z2320 109),Z3489,(R Z5409 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5603 u96 96) u112 112),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u93 Z1533 93),Z6682,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 (R u83 Z2616 83) 113),Z3880⟩,⟨⟨(R u76 Z501 76),(R Z5752 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u44 Z1832 44),(R (R Z7684 u24 24) u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2959,Z4663⟩,⟨⟨Z1003,(R Z6018 u122 122),Z1003,Z1003⟩,(R u44 Z2140 44),Z3242,(R Z5274 u79 79)⟩,⟨⟨Z1307,(R Z6462 u24 24),Z1307,Z1307⟩,(R u45 (R u14 Z2339 14) 45),Z3589,Z5444⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5493,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1404 83),(R Z6512 u92 92),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u49 Z2497 49),Z3684⟩,⟨⟨(R u72 Z286 72),(R Z5657 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6839,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2680 u120 120),Z4276⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5839 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1870 u108 108),Z7742,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3031,(R Z5194 u79 79)⟩,⟨⟨Z1065,(R Z6122 u24 24),Z1065,Z1065⟩,Z2232,Z3331,Z5320⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1479 29),(R Z6567 u64 64),(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u49 Z2525 49),Z3771⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5705,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1755,(R (R Z7127 u64 64) u92 92),Z1755,Z1755⟩,Z2780,Z4488⟩,⟨⟨Z898,(R (R (R Z5863 u56 56) u112 112) u120 120),Z898,Z898⟩,Z1967,(R u44 Z3066 44),(R (R Z5230 u79 79) u112 112)⟩,⟨⟨Z1140,(R Z6246 u24 24),Z1140,Z1140⟩,(R u44 Z2263 44),Z3427,(R (R Z5378 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5582 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1500,Z6624,Z1500,Z1500⟩,(R u49 Z2577 49),Z3854⟩,⟨⟨Z455,(R Z5737 u96 96),Z455,Z455⟩,⟨Z1818,(R Z7530 u64 64),Z1818,Z1818⟩,(R (R Z2836 u103 103) u120 120),Z4580⟩,⟨⟨(R u83 Z968 83),(R Z5988 u92 92),(R u83 Z968 83),(R u83 Z968 83)⟩,Z2030,Z3158,(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨⟨(R u72 Z1233 72),Z6378,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u109 Z2324 109),Z3512,(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5607 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1556 29),Z6696,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2648,Z3884⟩,⟨⟨Z524,(R (R Z5770 u56 56) u120 120),Z524,Z524⟩,⟨(R u44 Z1836 44),(R (R Z7696 u64 64) u92 92),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2967,(R (R Z4677 u56 56) u120 120)⟩,⟨⟨(R (R Z1010 u19 19) u24 24),(R Z6026 u64 64),(R (R Z1010 u19 19) u24 24),(R (R Z1010 u19 19) u24 24)⟩,Z2156,Z3263,(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨⟨Z1323,(R Z6474 u24 24),Z1323,Z1323⟩,(R u45 Z2383 45),Z3615,(R Z5454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5503 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1415,(R Z6520 u92 92),Z1415,Z1415⟩,(R u113 Z2506 113),Z3735⟩,⟨⟨Z317,(R Z5662 u96 96),Z317,Z317⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6850,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2719 113),Z4373⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u109 Z1917 109),(R Z7786 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3037,(R Z5205 u79 79)⟩,⟨⟨(R u93 Z1083 93),Z6140,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2238 u108 108),Z3351,Z5345⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5547 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1486 93),Z6582,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1762,(R (R Z7247 u64 64) u92 92),Z1762,Z1762⟩,(R Z2784 u120 120),(R Z4528 u96 96)⟩,⟨⟨Z907,(R (R Z5869 u56 56) u120 120),Z907,Z907⟩,Z1973,Z3083,(R Z5235 u79 79)⟩,⟨⟨Z1145,Z6264,Z1145,Z1145⟩,(R u45 (R Z2312 u13 13) 45),Z3454,Z5388⟩⟩,⟨⟨⟨Z141,(R Z5593 u112 112),Z141,Z141⟩,⟨(R u29 Z1504 29),(R Z6664 u122 122),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2589 49),Z3866⟩,⟨⟨(R u14 Z476 14),(R Z5742 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u44 Z1823 44),(R (R Z7634 u24 24) u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u49 Z2895 49),Z4593⟩,⟨⟨(R u83 Z980 83),Z5996,(R u83 Z980 83),(R u83 Z980 83)⟩,(R u72 Z2069 72),(R Z3205 u122 122),(R (R Z5258 u79 79) u96 96)⟩,⟨⟨(R u29 Z1255 29),Z6394,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2330 45),Z3540,Z5417⟩⟩,⟨⟨⟨Z244,(R (R Z5634 u56 56) u120 120),Z244,Z244⟩,⟨(R u29 Z1566 29),(R (R Z6708 u64 64) u122 122),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2653 u56 56),(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z531,Z5776,Z531,Z531⟩,⟨Z1848,(R (R Z7711 u64 64) u92 92),Z1848,Z1848⟩,Z2999,Z4684⟩,⟨⟨(R u83 Z1019 83),Z6036,(R u83 Z1019 83),(R u83 Z1019 83)⟩,(R Z2184 u108 108),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z5299 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1354 u92 92),(R (R Z6482 u24 24) u122 122),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2394 45),Z3620,(R Z5461 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20112 ok20112)
