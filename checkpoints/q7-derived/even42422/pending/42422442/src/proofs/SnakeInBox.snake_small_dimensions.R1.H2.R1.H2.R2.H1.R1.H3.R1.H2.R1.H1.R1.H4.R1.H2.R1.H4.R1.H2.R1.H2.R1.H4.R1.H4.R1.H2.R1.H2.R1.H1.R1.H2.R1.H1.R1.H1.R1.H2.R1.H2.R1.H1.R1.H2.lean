import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 1153056760107286632) (lf 57349)) (node (lf 8486322021408760414342) (lf 1008911879311720512) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 108862791794726) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479126669) (lf 774708756574732316) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218744414351) (lf 1008889885857742872) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 16845668388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 17181802604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8264898036627138740254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 90170355744804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 8265006128515753967656) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130533262801600592) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1044943972181000240) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 95668451541038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 7084252369413516525592) (lf 128105521160359) (lf 128105521160359)) (node (lf 126457193447558) (lf 105558351347776) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 16375513136) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 13087506460) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369129474381414440) (lf 7526983236581629083676) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990867) (lf 16846094424) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 1098955282677366796) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 810734799580200990) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1130517866820010022) (lf 761931) (lf 761931)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 6510092317) (lf 10201727000) (lf 6510092317) (lf 6510092317)) (node (lf 8389107741) (lf 7896071249239915102252) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 140753998102576) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 138551552508028) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 9297870665461944008728) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 13690830920) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484325) (lf 130855037943876) (lf 16980484325) (lf 16980484325))) (node (node (lf 114358941237388) (lf 1134996726899245086) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691524) (lf 85221546786828) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986683961) (lf 8560117990604973473806) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759301653) (lf 1135012667535679552) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953443865) (lf 7896125284738862252062) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 138004279394352) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 1153055656032239652) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 819742003264143390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 114359142055956) (lf 7852597349) (lf 7852597349)) (node (lf 3408225) (lf 9076689904751377694788) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476787339) (lf 83567716098072) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 6715425574329711493144) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1135030259721961550) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960209) (lf 134154378182736) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190675) (lf 1008898686447255592) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1134992876326420508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130512367651176462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050138345532) (lf 8560027921910960783380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237595) (lf 1008918479804039244) (lf 237595) (lf 237595)) (node (lf 833265998702641304) (lf 774711500119310376) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2072797) (lf 1130512371275055172) (lf 2072797) (lf 2072797)) (node (lf 3244337) (lf 1153052357631524902) (lf 3244337) (lf 3244337))) (node (node (lf 56628540203047) (lf 918828891647868972) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624304824) (lf 8264961099116549947444) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 17181098006) (lf 16443547813) (lf 16443547813)) (node (lf 3162479) (lf 1153040265150922822) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1179720) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758931077) (lf 1008906378532159542) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 819744752848519196) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 963853888912998424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 1269808) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 17181884534) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 13087637548) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091735) (lf 7084324430306089467934) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 1130511269615927332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 9002893895968383074326) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 16912449603) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056347) (lf 8265060171711282511912) (lf 2056347) (lf 2056347)) (node (lf 123710025179345) (lf 1130538760359821392) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 1044949469739221040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 105562780491840) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580068) (lf 7895909108658213191704) (lf 127554691580068) (lf 127554691580068)) (node (lf 48933166964805) (lf 918839882334961728) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 108863999754296) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717953587) (lf 86871887822876) (lf 7717953587) (lf 7717953587)) (node (lf 16443449555) (lf 16846258284) (lf 16443449555) (lf 16443449555)) (node (lf 135805995245751) (lf 8707754992490189996044) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 107214598111286) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558569) (lf 819741998432305182) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 1130533259983028262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408159) (lf 972867685371478052) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 783712106733486108) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 11543314476) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 9076734934150581715000) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 734172511369134104) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 7084306412609045069848) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 14362001480) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 114362497499206) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 8264952078723155656732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269451923604) (lf 1062934733606715404) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693418338862694456) (lf 7969930266636251168782) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972893717) (lf 12885450816) (lf 5972893717) (lf 5972893717)) (node (lf 106115288719541) (lf 1008893184392675358) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 138004682096688) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 1107976775717486630) (lf 3424553) (lf 3424553))) (node (node (lf 99517145063557) (lf 86871082909726) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 918829986596061230) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 135249863294996) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 9076734940747651481668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 963859940656201752) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 129756868477016) (lf 17248919785) (lf 17248919785))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 963856087936253980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1130533258372415502) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345000124) (lf 1062930883168043028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 6715398561528040243240) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 972885279906660420) (lf 16980353181) (lf 16980353181)) (node (lf 3359031) (lf 972878680487821360) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 864786795630952494) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922744) (lf 8265006135112823734324) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167)) (node (lf 3162487) (lf 1153056757825585222) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204359) (lf 89620802043934) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 14362476630) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834058006599) (lf 112162400469046) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 12348489776) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 918841536836894748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791076940) (lf 16845832248) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16980549875) (lf 7305649320498383061004) (lf 16980549875) (lf 16980549875))) (node (node (lf 87421443301523) (lf 1008901984982138926) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 1130531060825522212) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 7969930271034297679894) (lf 3244303) (lf 3244303))) (node (node (lf 2080612377) (lf 774702708455473176) (lf 2080612377) (lf 2080612377)) (node (lf 4362575917) (lf 9298167911833444024360) (lf 4362575917) (lf 4362575917)) (node (lf 141302345441489) (lf 1130533264412213352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293509) (lf 1062968266563715120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 9664315459) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 6346391613663047041048) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1008911876090347584) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564993069) (lf 129754720993336) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 783705509597364358) (lf 878307491057238046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 8264898035527627112476) (lf 12282388627) (lf 12282388627)) (node (lf 16443482329) (lf 16846323828) (lf 16443482329) (lf 16443482329)) (node (lf 1112522164304265398) (lf 8707836057283482812428) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 864777995108745246) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (node (lf 3211553) (lf 7305739405685070168100) (lf 3211553) (lf 3211553))) (node (node (lf 1466531) (lf 918820095554846748) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 11543363628) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 101164599672846) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 1153049060304551992) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 878288798956634136) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 6641602569237720039448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 13690847308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 61030076637231) (lf 130855172161606) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 100066027552796) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 698139315632504846) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 9076770939857856561166) (lf 1024123) (lf 1024123))) (node (node (lf 119307280507029) (lf 123156241842248) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107875993) (lf 117658348077086) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 17181925424) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 9002839861568947552294) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 10604380190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864796144030826654) (lf 8265060175009817395246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 101165136543766) (lf 15906709733) (lf 15906709733)) (node (lf 3309923) (lf 1153055658179723332) (lf 3309923) (lf 3309923)))) (node (node (node (lf 112709673787531) (lf 1134996726496591896) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189349415) (lf 8264961083723387158552) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 16845471756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753462198504) (lf 129757942218856) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 140754333843470) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050817) (lf 1153055654958497812) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946329101) (lf 639043) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 8264925063722461151272) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 1098979471933243440) (lf 3359035) (lf 3359035))) (node (node (lf 127005875314855) (lf 864790094165835828) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 127554355527716) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 1153049061915164752) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 107213659177000) (lf 1335435) (lf 1335435)) (node (lf 57728186064937) (lf 6198808653873847435288) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 14496235568) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 1134996726765027356) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 6420178592157042720796) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 16845946950) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461493) (lf 828739301008605196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985504407) (lf 864790095440904244) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 783713201815928862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 1130538757407031332) (lf 14564384921) (lf 14564384921)) (node (lf 3424537) (lf 9076897045045469675542) (lf 3424537) (lf 3424537))) (node (node (lf 6509813785) (lf 83572547977240) (lf 6509813785) (lf 6509813785)) (node (lf 4094074909) (lf 8264925065921484406828) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 140754334580840) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293511) (lf 1099008059235991600) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 123156242235488) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 7526983234382605828120) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 9298167925027583557696) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484331) (lf 114362363281476) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697059469) (lf 107212987547678) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 774704903049543708) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 2097403) (lf 16443449493) (lf 16443449493)) (node (lf 7986913369) (lf 1153003977508569102) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026205551489900678) (lf 963875884313002048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 138001863180336) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 8707755005684329529380) (lf 3260709) (lf 3260709))) (node (node (lf 55528894341157) (lf 10470162460) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 8264952088618760306734) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 9932505108) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 1153055657374416952) (lf 3391835) (lf 3391835)))) (node (node (node (lf 80396297311661228071944203) (lf 810737553325326360) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 118761215164496) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 107213658587176) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 7896071240443822080028) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 85221681004558) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153052356020912142) (lf 2056427) (lf 2056427))) (node (node (lf 118757524684948) (lf 1597512) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115288604825) (lf 6420241649148895789096) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305037) (lf 1130537659237564472) (lf 15101305037) (lf 15101305037)) (node (lf 3457327) (lf 9076770953051996094502) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 864783497096069160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 117659421818926) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 127553416003606) (lf 16443613413) (lf 16443613413)) (node (lf 3195245) (lf 1153035867104346182) (lf 3195245) (lf 3195245)))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 7896071238244798824472) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 16845537300) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753327947984) (lf 17181769832) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10537312389) (lf 918841537910636588) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 6420223629252828135454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1130504671606538262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 1135030262339436640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 7084369471799921393704) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130533262130511942) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 972885277557686320) (lf 3506491) (lf 3506491))) (node (node (lf 127005338427527) (lf 12214992950) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 17181212708) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 1153056758496673872) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 1153056760509939822) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135012668878323776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 105565330604086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 114360350015526) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 878296495806578716) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 10201137176) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 11141341222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 17181818990) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 1135001675037114412) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 92369580261406) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 90168208261156) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 828744798566744086) (lf 3449251) (lf 3449251))) (node (node (lf 2080563215) (lf 15033172035) (lf 2080563215) (lf 2080563215)) (node (lf 2056371) (lf 105564391079976) (lf 2056371) (lf 2056371)) (node (lf 6510338137) (lf 1130534362313244752) (lf 6510338137) (lf 6510338137)) (node (lf 3440961) (lf 1062958370958917680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 98966986424372) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 702645109585575960) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 963875879145504832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 16509747248) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 756694358199435294) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 711654508266242076) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 15570526312) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 1107962482066325516) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 7896017198347805163550) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 1130522264866586662) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 1153012775078117412) (lf 3490077) (lf 3490077))) (node (node (lf 6510092313) (lf 711654512695427100) (lf 6510092313) (lf 6510092313)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349)) (node (lf 3490125) (lf 8707755016679445807160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617434119) (lf 1335440) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 86871619387416) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 117653516173384) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 134153572876356) (lf 15906676941) (lf 15906676941))) (node (node (lf 13959831694) (lf 1134993975838007326) (lf 13959831694) (lf 13959831694)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679371776148) (lf 882790748511567884) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852597337) (lf 9076626824669780443150) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945346069) (lf 1135014321366990912) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543145) (lf 8265060166213724373022) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 129752774836272) (lf 2056395) (lf 2056395)) (node (lf 3260711) (lf 1153056755543883812) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 864777999537930270) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 100067235512366) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 118757188632596) (lf 7047258181) (lf 7047258181)) (node (lf 3440993) (lf 1153030369411907652) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 107212584845336) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 15033172046) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936169) (lf 135253889826896) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268876947) (lf 1134999476013858856) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 10469572636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130517865209397262) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 8707601874500905631764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 253979) (lf 1135019264605519939) (lf 253979) (lf 253979)) (node (lf 864792845495894168) (lf 7895981175048344272936) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810589) (lf 936856485035114564) (lf 1810589) (lf 1810589)) (node (lf 3326257) (lf 1153055656166457382) (lf 3326257) (lf 3326257))) (node (node (lf 88859811084653856798556166) (lf 94567664304172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 9076843028238220197958) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 107212585435160) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 13691387980) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 1135007169977581622) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 864780749122306076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 10201186328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 1007664) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 8707529812508821061644) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 891802896575283236) (lf 5973401673) (lf 5973401673)) (node (lf 3358987) (lf 9076680872263355498518) (lf 3358987) (lf 3358987))) (node (node (lf 999903581552459926) (lf 16913031292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 1008898681950814248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 1130531064315183192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178821) (lf 1062963868517138480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 107215269789760) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 8264843990133075312664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 114361557975096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 6346436651858344083484) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 15973179502) (lf 14564352149) (lf 14564352149)) (node (lf 135805928259798) (lf 1153030365653811212) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532423) (lf 1008906383028650038) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 100066161770526) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1071947981182058534) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 1044925280483147812) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 810733704497758236) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 17181016076) (lf 1925351) (lf 1925351)) (node (lf 3178833) (lf 1153035866164822072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 878287699444989976) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 756688305114120216) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 15033172040) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 118760544075846) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 98966515908636) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854576788) (lf 1130533258238197772) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13872483031964266987576) (lf 9076734911060837531662) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 5973155865) (lf 13087801408) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 10603839518) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 138005084799024) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 140748628820006) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 963857191340261406) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 95662746697774) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 90170020102166) (lf 7852564549) (lf 7852564549)) (node (lf 3539297) (lf 1153035866970128452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9887797121270128132100) (lf 963877532842246168) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674252) (lf 9297969744653746339864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 138552827412566) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709713) (lf 130856380121176) (lf 15906709713) (lf 15906709713))) (node (node (lf 86321931657349) (lf 878297596391964716) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 10469621788) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1071941932995690510) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 7305739396888977145876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 783718698971414568) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1130522266879852612) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 1044936275599491120) (lf 3408183) (lf 3408183))) (node (node (lf 96218610196615) (lf 95667175931950) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441906360) (lf 105565196386356) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 108862657576996) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 9076770976141740277840) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 86871082819614) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 15033565280) (lf 31339370061861) (lf 31339370061861)) (node (lf 56630151028807) (lf 1008906378532208694) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258153) (lf 13153894448) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046286980775231620) (lf 107212853329948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 138548666662936) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206733) (lf 13154607172) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 11678277678) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 9297933719155262193694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 1062939682415673380) (lf 6510288921) (lf 6510288921)) (node (lf 3277077) (lf 9076734915458884042774) (lf 3277077) (lf 3277077))) (node (node (lf 4362330141) (lf 783709907710230552) (lf 4362330141) (lf 4362330141)) (node (lf 4362575901) (lf 123156577386536) (lf 4362575901) (lf 4362575901)) (node (lf 9445746397716005191888) (lf 1130534363923857512) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342661) (lf 1108004263508508720) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 13087408206) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 12885540928) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162339885) (lf 135252279214136) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 783713206245908618) (lf 918821190502998046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308953267) (lf 92369446043676) (lf 16308953267) (lf 16308953267)) (node (lf 14832836757) (lf 16510050422) (lf 14832836757) (lf 14832836757)) (node (lf 135805122822326) (lf 1153049057351761932) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7895918115861830975622) (lf 107215269199936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 7896071241543333707806) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 140754334040102) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 8560118002699601379364) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 85771571281948) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 9003074058645175894072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 756694357796782104) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 774702704026288152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 8265105227498765598796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61029808201775) (lf 134153707094086) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7748434236364146507923) (lf 810740302842593320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 864776895194464284) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 738675560569667598) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007731) (lf 1153040261392826382) (lf 1007731) (lf 1007731))) (node (node (lf 119309428007063) (lf 123158389325896) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703145) (lf 9298167906335885885470) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755165) (lf 1130511270958104632) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 1153022670817132582) (lf 3506477) (lf 3506477))) (node (node (lf 8412526040113757855906) (lf 774711504548495400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1008901980485697582) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 107762206408726) (lf 16443580645) (lf 16443580645)) (node (lf 3342691) (lf 7969930297422576746566) (lf 3342691) (lf 3342691)))) (node (node (node (lf 95118293049483) (lf 1135014318682636312) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 100065759117336) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 10403037198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723298000) (lf 130857453863016) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10268876933) (lf 878307491996762156) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258007) (lf 123155772080156) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 137998641790996) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224555201) (lf 1153056754470141972) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 85837127663780156267462668) (lf 1597518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 7084360464600666636328) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 1130537660042870852) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 1107986671322202160) (lf 3391803) (lf 3391803))) (node (node (lf 127004935774343) (lf 12080775220) (lf 127004935774343) (lf 127004935774343)) (node (lf 680003) (lf 112162266251316) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 129753378816036) (lf 7449927751) (lf 7449927751)) (node (lf 3506553) (lf 1153051260938453072) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597579) (lf 94568939913260) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848227364) (lf 6346382606463792283672) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 127008023044231) (lf 123157516910646) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241449) (lf 15570108464) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961448981879698046982) (lf 1135014318951071772) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 6641539521041959993372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123159329734800) (lf 13959913552) (lf 123159329734800) (lf 123159329734800)) (node (lf 16980549813) (lf 891789696731316236) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171548823) (lf 864790088998453300) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 91269867372582) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522841) (lf 1153056754604359702) (lf 3522841) (lf 3522841))) (node (node (lf 6510092319) (lf 918817896531591192) (lf 6510092319) (lf 6510092319)) (node (lf 8389107765) (lf 98967589650476) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564909264) (lf 1130534364192292972) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342663) (lf 1108016358136594480) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882795696851353733) (lf 123154966773827) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11745452171) (lf 711652309242986520) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 123158187999296) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 118760409858116) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731948684) (lf 1008895937332641822) (lf 9731948684) (lf 9731948684)) (node (lf 29140480991253) (lf 7895981168451274506268) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482309) (lf 698136016963354636) (lf 16443482309) (lf 16443482309)) (node (lf 7986913337) (lf 1153012773601722382) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551422750854) (lf 1008911880586788928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638497305) (lf 963857187447832606) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 138001997414448) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 9002902910864219226148) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 756691608480841758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 98967723868206) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 101165002326036) (lf 1990819) (lf 1990819)) (node (lf 3490139) (lf 1153056756886061112) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597722763) (lf 819744752580083736) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 138552156323916) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 127557308317776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 918826693899681832) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 8265006121918684200988) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 137998239137806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 6125057704176870785044) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850667668) (lf 112161125417036) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7084382990303170461848) (lf 6641602578033813061672) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16980386013) (lf 1107986671658254392) (lf 16980386013) (lf 16980386013)) (node (lf 3506479) (lf 9076843010646034153510) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 11275468840) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 123156980039726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 129752439291926) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 8560262136579375169606) (lf 3244397) (lf 3244397)))) (node (node (node (lf 95117487743109) (lf 734173611149213724) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 8265006119719660945432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523106831) (lf 10403102742) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 130857722298476) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 107213927071788) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 6641584558137745408030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 1130534358420930582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 8707601875600417259542) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 1135030259721961539) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 819747495990444072) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1130534361642156102) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 1044942872669356080) (lf 3522875) (lf 3522875))) (node (node (lf 6715398561535624495238) (lf 105562780532800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 11140464678) (lf 16040927463) (lf 16040927463)) (node (lf 3375485) (lf 9076843038133824847960) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1153056760912593012) (lf 1106053)) (node (lf 1384489) (lf 12886081600) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 918834384642572342) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 118758396592166) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 9298077831044803428376) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 135256305746036) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836387863) (lf 11544059948) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 6420241643651337650206) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 137999715532836) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1107967979624464406) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 1008898681950765096) (lf 1400987) (lf 1400987)) (node (lf 6510288977) (lf 1130537660848177232) (lf 6510288977) (lf 6510288977)) (node (lf 3506497) (lf 140750776483888) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 107214464483380) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513444) (lf 7526974227183351070744) (lf 101166412513444) (lf 101166412513444)) (node (lf 1035945575395639430) (lf 1008911876090298432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 2097200) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 774708756708950046) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 7895918118056491204636) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 16846225512) (lf 14430134419) (lf 14430134419)) (node (lf 65427854778423) (lf 8707691942095406694412) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 8264952079822667284510) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1044926383417786406) (lf 778323) (lf 778323)) (node (lf 3522845) (lf 828752495148138532) (lf 3522845) (lf 3522845))) (node (node (lf 1297089473536032792) (lf 756690508969213980) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 9002902921859335503928) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 1179715) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 6641584554839210524696) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 639048) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 135253084520516) (lf 15906676909) (lf 15906676909))) (node (node (lf 13959831692) (lf 1135014319085289502) (lf 13959831692) (lf 13959831692)) (node (lf 93091568025198314593337380) (lf 810733699665920028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 936833944040112140) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852597305) (lf 7674737325460087685134) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410071) (lf 12885426211) (lf 3825410071) (lf 3825410071)) (node (lf 4362543129) (lf 112160789856286) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 138004547862576) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 828753594659766310) (lf 3309863) (lf 3309863))) (node (node (lf 95119098552453) (lf 86871082860574) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 127553281785876) (lf 7047258149) (lf 7047258149)) (node (lf 3473761) (lf 7969930296323065118788) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 7527082313574408159256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 16912449614) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040927441) (lf 17181573200) (lf 16040927441) (lf 16040927441))) (node (node (lf 99516339626131) (lf 1135014319756378152) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1130531059349127182) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 9002749779680795328532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221195) (lf 1135019269370642508) (lf 221195) (lf 221195)) (node (lf 864792845361676440) (lf 8264916056523206393896) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353229) (lf 1130517868833275972) (lf 16980353229) (lf 16980353229)) (node (lf 3391797) (lf 1153056755678101542) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120682653817520134) (lf 1008900884195442732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 7527136372163099492404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 11006246948) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342703) (lf 1153049061244076102) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 89620667826204) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 123154966773838) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026932878448541828) (lf 12214403126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 135251071254566) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 878307490923020316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 2056240) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 1153002877862707212) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832446984199) (lf 864786796906020910) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802102669479) (lf 774706002561171486) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 1130512369127571492) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391755) (lf 7674737329858134196246) (lf 3391755) (lf 3391755))) (node (node (lf 999903581552459918) (lf 702645114417414168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 11274928168) (lf 1548349) (lf 1548349)) (node (lf 123709890961617) (lf 1130534362850115672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195205) (lf 140751447654448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 13087408200) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 85772107743256) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933703852103) (lf 9298077853035035983936) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 118759604551736) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 864780749256523806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 6420223628153316507676) (lf 12148170899) (lf 12148170899)) (node (lf 16443400389) (lf 16846274670) (lf 16443400389) (lf 16443400389)) (node (lf 135805928259766) (lf 7969930265536739541004) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 864777994706092062) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1130534359494672422) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 1098968476816900132) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 864776900026302492) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 112161729380396) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887)) (node (lf 3244369) (lf 9076770962947600744504) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 734173610880778264) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 8264898033328603856920) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 16912449608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 127556637229126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 819740898920677404) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 1693418338057388088) (lf 8560262105793049591822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988180) (lf 112163272884296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719529) (lf 8265105202209998159902) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 135248185573424) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 7305739406784581795878) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 1008893187614048286) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 963865983540854830) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 91269531746326) (lf 7852564517) (lf 7852564517)) (node (lf 3162467) (lf 9076843027138708570180) (lf 3162467) (lf 3162467)))) (node (node (node (lf 86321394720907) (lf 1008895936929988632) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 98966247473176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 135254426697816) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 8265105201110486532124) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1130534357884059662) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 9003074038853966594068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 117653516173379) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 783718699374067752) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 1062950674377408560) (lf 3424567) (lf 3424567))) (node (node (lf 127005338443943) (lf 1008901983707070510) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 1008905279020531764) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 114360215797796) (lf 7047274567) (lf 7047274567)) (node (lf 3375481) (lf 1153040265822011472) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 107212988088350) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 16912613500) (lf 57727649128485) (lf 57727649128485)) (node (lf 43435608825863) (lf 12214452278) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047028777) (lf 13288128560) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980976582788) (lf 1008895937198424092) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 6198817663272125448220) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 16845930564) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 8707601870102859120652) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 11677491246) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 1130533259848810532) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 1153040261929697302) (lf 3277079) (lf 3277079))) (node (node (lf 6509813789) (lf 819738704729260056) (lf 6509813789) (lf 6509813789)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 1013431976714764496) (lf 1130537662458789992) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 140751984590896) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 117660831580246) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 7084261376612771282968) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 17181376568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908614) (lf 918841536971112478) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308920467) (lf 7084324429206577840156) (lf 16308920467) (lf 16308920467)) (node (lf 16443449541) (lf 16846340214) (lf 16443449541) (lf 16443449541)) (node (lf 1112522164304265398) (lf 1153051256375050252) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 918839882200670272) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542185) (lf 8265006123018195828766) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 101165472088112) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 8707691955289546227748) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 1008892088102420508) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 123156845821996) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315)) (node (lf 3473751) (lf 1153051259327840312) (lf 3473751) (lf 3473751)))) (node (node (node (lf 891803995751956615) (lf 774708756306296856) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 90673421238057828838834188) (lf 7895981166252251250712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 117661435084876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 135253218738246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 819747502097350696) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 7527136358968959959068) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 1130493675953225742) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 9076842997451894620174) (lf 2072827) (lf 2072827))) (node (node (lf 119309428007061) (lf 138551552344136) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 123155906297886) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 1130517868027969592) (lf 8389369885) (lf 8389369885)) (node (lf 3359023) (lf 8560226090190170095654) (lf 3359023) (lf 3359023))) (node (node (lf 8412490009117514285188) (lf 783718703803252776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 11677581358) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 108861718052886) (lf 15638241477) (lf 15638241477)) (node (lf 3178857) (lf 8560226107782356140102) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112710479093899) (lf 10939990040) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 864774696171208728) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 16845488142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198480) (lf 134155988795496) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12147957909) (lf 107213927022636) (lf 12147957909) (lf 12147957909)) (node (lf 65425170161703) (lf 138548935098396) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 1130531059751780372) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 6125057705276382412822) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 14362001475) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 3440955) (lf 140749836845104) (lf 3440955) (lf 3440955))) (node (node (lf 100617059360903) (lf 864791193677463606) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1008905279020580916) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 134151425392676) (lf 7449927719) (lf 7449927719)) (node (lf 3539321) (lf 9076870055333542608976) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335443) (lf 94567664214060) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 6641530511643681980440) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200121538) (lf 138550679928886) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 15838576688) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961593105863866925062) (lf 10940022812) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369121227842879528) (lf 7084261378811794538524) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728595) (lf 16846028880) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 936825693676109836) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 918833290969448500) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 137999849750566) (lf 15101272217) (lf 15101272217)) (node (lf 3375389) (lf 747687701318516772) (lf 3375389) (lf 3375389))) (node (node (lf 4362313753) (lf 1008889889079164952) (lf 4362313753) (lf 4362313753)) (node (lf 4094009373) (lf 8264961094718503436332) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214430691536) (lf 1130537662727225452) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375437) (lf 140753461166128) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 138549405024380) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 7895918115857467949080) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 127556503011396) (lf 15906726061) (lf 15906726061))) (node (node (lf 114358941237388) (lf 1008893184392585246) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 738675560435449868) (lf 14832672917) (lf 14832672917)) (node (lf 7986815065) (lf 140747018207246) (lf 7986815065) (lf 7986815065))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 10603790366) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 138002668585008) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 8707836070477622345764) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 774706006990356510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 819750794525327406) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 107762072190996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 864780748853870616) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 8264925054926368129048) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1008923970718318670) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960233) (lf 129756331606096) (lf 16040960233) (lf 16040960233))) (node (node (lf 10182836929063844724740) (lf 918841537642201128) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 882790748645785614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050675347516) (lf 738671705970737172) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118759605084310) (lf 112163272900684) (lf 118759605084310) (lf 118759605084310)) (node (lf 864792845495992488) (lf 7084324435803647606824) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101304989) (lf 1130538758749208632) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 1153049059096592422) (lf 3178801) (lf 3178801))) (node (node (lf 30239724216359) (lf 783720902826508332) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744825) (lf 138550143057966) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 134150485868566) (lf 15906676901) (lf 15906676901)) (node (lf 3309933) (lf 8781623065464292442182) (lf 3309933) (lf 3309933)))) (node (node (node (lf 112709673787525) (lf 878288799225069596) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806735) (lf 16845553686) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 1008900885470511148) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 7084306415907579953182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 747687708499165220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 9002749780780306956310) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873420) (lf 1135030264486920288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 8264961092519480180776) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130522267685158992) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 936857579513495600) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 918839886764146752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 101166210285606) (lf 16577798375) (lf 16577798375)) (node (lf 3391869) (lf 9076870059731589120088) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 9664315464) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369609413) (lf 963870381587365942) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 810737553593761820) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 112160387203096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 393243) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 17181868148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 828752501791981604) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 9076626829067826954262) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 16912769148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 11274879016) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1107999865797787728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 972891874627551280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 105564056191040) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 702645109988229144) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453701) (lf 12885491776) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 107764488110136) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 774706001822973982) (lf 96217938927759) (lf 96217938927759)) (node (lf 3557187603) (lf 8264852999531353325596) (lf 3557187603) (lf 3557187603)) (node (lf 14564352197) (lf 15838961772) (lf 14564352197) (lf 14564352197)) (node (lf 13798700558169410289718) (lf 1153029266142167052) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 98966650126366) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 1130531060959739942) (lf 1007699) (lf 1007699)) (node (lf 3359007) (lf 891802890870849572) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 774704907478728732) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 918828887084433452) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 140753998143606) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 9076689898154307928120) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 1597584) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 6715371531134182948888) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1008923970718318664) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 17181474884) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 810733700068573212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070428668052) (lf 1130531059214909452) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7047159865) (lf 7969885230639977381902) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410069) (lf 12886237248) (lf 3825410069) (lf 3825410069)) (node (lf 3825541145) (lf 963857187447881758) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956932425629850) (lf 130852286480432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326247) (lf 936839987327270950) (lf 3326247) (lf 3326247))) (node (node (lf 125905692598437) (lf 918821195066474526) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 105564793733166) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 129752305074196) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 8707800059272789360708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 107212584894488) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 810731501045317656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 9298167937122211463254) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936145) (lf 127557845188696) (lf 17248936145) (lf 17248936145))) (node (node (lf 10537312403) (lf 11275624488) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 112160655638556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1062927584632987662) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 828743699055116308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286299) (lf 13691543628) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 94569274638376) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 972885277557686299) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 891813885987192880) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 11543904300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922748) (lf 864790089736650804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1153055658313941062) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 107212853870620) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1179726) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 17181229094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 107212853280796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 117657945423896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513254010252525640) (lf 12349300792) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852564533) (lf 6789140486433576091660) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546404981246148614) (lf 107214061289518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 1130522264732368932) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 9076689879462610255894) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 711652313672171544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 8265105207707556298792) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474265) (lf 1130537661385048152) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227973) (lf 1044953867785797680) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 112159850332227) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237604) (lf 6198817661073102192664) (lf 127555698237604) (lf 127555698237604)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 127555697705016) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 711647915559436422) (lf 864777994370547742) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 7084306414808068325404) (lf 16308936883) (lf 16308936883)) (node (lf 14161584277) (lf 16375832692) (lf 14161584277) (lf 14161584277)) (node (lf 135805928128694) (lf 8707800028486463782924) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145159) (lf 12214362166) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772715033) (lf 7527136360068471586846) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 1130537658029604902) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 140748494602276) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 85771571232796) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 1008900880974069804) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 9529851918) (lf 1892547) (lf 1892547)) (node (lf 3359063) (lf 1153040264211398712) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 711652308504789016) (lf 11208417415) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 92369177608216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 1008918473160114252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 129755660517446) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 819740899323330588) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587159) (lf 140754333827084) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693417238545760312) (lf 8781623034677966864398) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462613) (lf 13086867528) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 9298122870339612098590) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 138005219033136) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 8707691956389057855526) (lf 3440941) (lf 3440941))) (node (node (lf 125906229436549) (lf 1134993977180651550) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 11677532206) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 10066722838) (lf 6778560549) (lf 6778560549)) (node (lf 3228003) (lf 1153049061109858372) (lf 3228003) (lf 3228003)))) (node (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 10403020812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248886993) (lf 17181638744) (lf 17248886993) (lf 17248886993))) (node (node (lf 10537345173) (lf 819749701120606252) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508519) (lf 9298122869240100470812) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 140747018035214) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050849) (lf 1153051256911921172) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 138551552344142) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 7895990182247599030312) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 1130533261996294212) (lf 6510338127) (lf 6510338127)) (node (lf 3506487) (lf 1071957873766367280) (lf 3506487) (lf 3506487))) (node (node (lf 100616656707719) (lf 11678122030) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 12080185396) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 118758262374436) (lf 7047274535) (lf 7047274535)) (node (lf 3424633) (lf 9076843033735778336848) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 92369916657704) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 5829873772398985314328) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 13959299120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 6346391615862070296604) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 13288824902) (lf 14027432081) (lf 14027432081)) (node (lf 16980549861) (lf 9002749775282748817420) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421443301511) (lf 819754099167117364) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 7084333437505344225310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1130534359360454692) (lf 15101272279) (lf 15101272279)) (node (lf 3375385) (lf 1153049058022850582) (lf 3375385) (lf 3375385))) (node (node (lf 4362330137) (lf 864774701003046936) (lf 4362330137) (lf 4362330137)) (node (lf 4094074925) (lf 7895990184446622285868) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 1130538761970434152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 140753058463792) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 123154966773795) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 711652308840333336) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429720636300764741676) (lf 108864805060676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 86866653634590) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 7527046286976412385308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564237461) (lf 2097307) (lf 14564237461) (lf 14564237461)) (node (lf 7986913385) (lf 666610813397794830) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026202252887867526) (lf 918841539252813888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 9298023791147809767454) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 107762541953072) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 8560181053094384680996) (lf 3227941) (lf 3227941))) (node (node (lf 29140078338053) (lf 1134992877669023772) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 138550008840236) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 135249460641806) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 9003083065844430651448) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 878296495538143256) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 8264916047727113371672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 9298167931624653324364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 17181491270) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 864783498371137576) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 864776895597117468) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 747682759824424974) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 9076870019049658892302) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 589891) (lf 101165338640532) (lf 101165338640532)) (node (lf 101716973658265) (lf 138549069316126) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843421) (lf 1130522266074546232) (lf 1843421) (lf 1843421)) (node (lf 3408175) (lf 9076734924254977064998) (lf 3408175) (lf 3408175))) (node (node (lf 8412526037914533249156) (lf 819747500822282280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575921) (lf 8265105211006091182126) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 114359276273686) (lf 15638241445) (lf 15638241445)) (node (lf 3211625) (lf 9076734941847163109446) (lf 3211625) (lf 3211625)))) (node (node (node (lf 112711552835723) (lf 10201096216) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060943) (lf 864774696573861912) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 10403086356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753462165712) (lf 135255500439656) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 6346436652957855711262) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1130534358286712852) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304157438144) (lf 738672805482364950) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 846763051944411276) (lf 14362894422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 98967321215016) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 1130517868967493702) (lf 6375989279) (lf 6375989279)) (node (lf 3473723) (lf 891820483057057840) (lf 3473723) (lf 3473723))) (node (node (lf 127005875364007) (lf 100065222393910) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 12080234548) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 135250937036836) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 1153055658985029712) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 107213927612460) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 6715317487938654404632) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661100425350) (lf 918839882200711232) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449976939) (lf 15972810800) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 10469531676) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 711654507863588892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761491) (lf 14496784472) (lf 1761491) (lf 1761491)) (node (lf 1135041812513980596) (lf 972854491231944716) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 1008905283517022260) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 123159866687640) (lf 1130504672680280102) (lf 123159866687640) (lf 123159866687640)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773))) (node (node (lf 6509797401) (lf 1134990678645768216) (lf 6509797401) (lf 6509797401)) (node (lf 8389107757) (lf 7527136367765052981292) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 140754334613612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 140753863868464) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 138548129792067) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8264852997332330070040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 112155421147208) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 129755526299716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114358941237388) (lf 1008913529518686238) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 94568469331996) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 747682759690207244) (lf 16443285653) (lf 16443285653)) (node (lf 7986815033) (lf 7969822180245194080270) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910037) (lf 1135012670153392192) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 918821190637289502) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 138003205521456) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 1153049058962374692) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 783713206245113886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 819750794927980590) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (node (lf 3375457) (lf 9002902928456405270596) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624254603) (lf 878307490654584856) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 95667712540696) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 14362001486) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248936173) (lf 130855843250256) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321931657363) (lf 92369916117032) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 1008892084880998428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 1130511268139532302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675216444) (lf 6789140490831622602772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118759605084308) (lf 1008918473160097859) (lf 118759605084308) (lf 118759605084308)) (node (lf 864792845495992472) (lf 774711499716657192) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810637) (lf 140754334187576) (lf 1810637) (lf 1810637)) (node (lf 3211569) (lf 9076870032243798425638) (lf 3211569) (lf 3211569))) (node (node (lf 25841275035655) (lf 864785696119324716) (lf 25841275035655) (lf 25841275035655)) (node (lf 141300197728441) (lf 7084369478396991160372) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 135249997512726) (lf 16443547845) (lf 16443547845)) (node (lf 3342701) (lf 9076770970644182138950) (lf 3342701) (lf 3342701)))) (node (node (node (lf 95118293082253) (lf 756694358065217564) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 963853888912949272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 11007123492) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 135255768875116) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 1008900880973979692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 756691604051656734) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 1130494776941264932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 9076536757075279380502) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 15033172003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 123160269340830) (lf 1130531063778312272) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 972886377069330480) (lf 3375425) (lf 3375425))) (node (node (lf 8486285992611741450374) (lf 105562780581952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512800755778) (lf 138550545711156) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257863) (lf 107763280150566) (lf 15638257863) (lf 15638257863)) (node (lf 3416479) (lf 1153055660595642472) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p28480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e2e185e90c2d1fe6305911689eb182c355410f818e050c08744f189ea13c225dc051097512ae25585468fb31fe43ec51358496171c2259124a2671cfc14e5131802e02da3f2c6550e8e1df43f2477190121dc41b5512f861a1aba896c5f308fe105a895c67f0d59132e0d69070898f131c29684caa253158c0bc475d86fe0a1a39fc75d0e7d048609086aaa24f18742d286aaa2370f14189836f07c10b4e1fa911a859b0b4c166838aa24b187c31b44bb8bfe12ea891c4a30a8d44862d785b10041447e182838a86370fbc17b831b222644368868798a23b0fdc2e8911b8066446a233c46708ba151a278c4f10a8d446e234840c840306b410047e98fee1fa288cc5ff0baa187288bc30d04013afe0a78ebea22b08f41c55113835217e40f2506b8c0241aa386c70d00b144461f785f709a21062887c4cd0d5d439e1e690e6a21b1ef43a244e98a6e11b2272c4e909ca151a2e5c27503c514061f685cb080513fe27f85350a01442e0299088a213127c27e51078cfe177c2de510585ee1f8a18dc5f709b2106218cc31906ee0c6a881c5d30c391f8e0d48714813706a413981e301361c463a087eb0e211d0e004800502611c562f7804303c910761fb841c88431d0c3f1871485d3013421042e585d20dbc17251018aae15e42ca507180a641c287fc11b0afa13f287ec0ef0ac6131209cc4eb083904d609c8011026943ee19a90f6a1f306ac01881d0a1ef0d1c1a18a62a1eb032407f50f38dde1662878c8030ea31f9c3a850ef846609fa876c5e303b143ae2578546a1d3016c045418d86e60db42bd818ca1cf0b9c1af50e587960c4a871c0c902651e9e3cf87ff0f4d06f60d38025049a06f2870c05b0161437e02d808e8d671b5437b46af8d5e16b435950af86d642bc3fd40d182d203442a350dd81ce435a101c60b040516761e3907e8b371674295859a8ef70dac3c4877a8edb1fc43b650db8d4629ca86cc563097e402a86bc563201505f60b3817ca1ab15ec2ca50d380b60232868c16d02ce0232867c4a10d0d433602d80aea19706bc11b8020a193404c1ac80fea18f0f1c1f050c5802616f2861c5f9082f0fbc20b50c187de011c20c50bf85560e2a3b0c7eb0ec142f630b81e3217702d43ea475d8fee1d7285cc20f1c1942de6c286b71b1142d62178c98a16708d414350b18b7a1b5c3418546a15f20243b850ad834e1cec0e050ab87760f6a854c6a30fdf200436487038e061fba200c3ed08011e563fb8794a14f069c0de4a2395a62a7c0cb8a228dbb1b4436e5027a04e27ea852c98f0326265a851c1831375428663d813f18ed02561f685c3086a1002048c091000e02523e6c3cd0f991a5e34b86910b791bae1cf86350dc1115e3e387c90f09062e0b4818a88a31144290845687d7159437543e987d60db41f4509f8c4e110238cc7f10e3141ae0d6830b0442080276ac5c5037912ee1fb906a895b12b425d854689db0c442764ecd85660e2a761c55f08e5108e1fb85ff08453b0600b81329d7f032409b46bd8d7a3b5476886c71d851af635e8ecd0d7e3afa35ec6c10d7a3b0220fc3f7083d42761fa81ab0072008284dc49f0a8d33b611a82648fc31fdc3f04ceb99da33ac2a347918bc600e420647358f7a1e42358c7f90e6913b633f86b0883f13b420f50998bfe4252835c4ed0845032e065838a8e7b13ac35847018e021cf2032c16d00c91c9e8358726a12f0fdc20f509587ee1082849c60521231834144508987ee4222847c1c50041423600b813aa117120c382872ca113183421050878c160802842c1ad04051c8e2ae8722a1070ec40bd508181f2039c01040f381c603cc010507f846a0a320bdc56302f510961fb8424a0fb0fdc3068424a0d3059c834507b835a18341015079874e0f9a83bc78f0e1f1fac387507587520f9a833c16720cd1e9640487a48e271f8c38947db8fd61f6a839c6d50dd51e363fc878ca0e3183410047af8fb61fac3c747a990121eba382c7050f5141be3e0874d8ffe1d32836c7fd0f8141ae40487fa8f671c0c3d9506182ce4182834c56720cf0e9c0be473b8f221ef439d40898ace0222390c7670fe21c82830c56920c141963c687f90fad418e0b4816d015d41861da817ca0bf1a341cd86dea0bb0cc45c3505b8ece1fc44005059846a0a2282bc5a10d5941563838804a0a7180c356505184522e1a827c3a507c140f61cc903ca09b0e94825c35907c141261aa901085230c741bf8290a08f021c0be5045835e06c41c55043846a09aa820c12102b140863689020a07f0124057503d8da2155434686dea0770ee4812471f8ffe1c7a81cd02b07b540de0e183ab04c940d6055818c81a303440c547658ffe1d92819c3f907f6151a818c2ab205f08d41d5838aa05b1b4419c868d07b61b74815c7fd0f0140a61d680ed2015409e4cc819d135d409615282fca0470d440ae50218aaa1b7a80fc0f502bd1f360b4811903151e1e39980b58fee1cfa059c0b3001e02d2384c7090f0d1bee37d87cd0b3d40761a8811d02b91d663f387588eab20243aa501b8192008280cc1690319405e24f84c48ffb1ffc3fe501590121c9a397c7c90e5d404e1a9901187460f82807c3ab04cd40362cf87d50fee1f32044c16701121c8e1d8817c8e0f1c1c391417b82ce03bc0bd500b82ce05ea804c43d08d9401e31583850a8d) (ReplayFast.packedGroup 6 0x47e62bd87cca3ef06540c98c24a3eb43c412851dd879e47728f9c6090839422e2bb810b0822422c0c251f1a0b60b1a8f7c7fd0f1147b607d900aa3d70f1c1f351e98a163f7a8f3c3c7051947962548546a3c7104427051e18aba457a8efc2a50ee1475e2bc91d6a3bb029c76a51db8aae165a8ecc35907d1475e28b8596a3ab029c14651d38c0207f23bec77d100947462f081d2a39f200438186cea39b18d437580692397200c3d08452a39301fc0be51c7878a0d2480841d1806a07428e2c1e9050d470e2eb81d2a383157483351bf83a607442d0800503fd46f62ae817ca377014484b4dcd878a0d3c1f240438086011c0228dcc808738040218dd4a323173c8c8501b8092406a3ffc04b0ffd44c60249131027546e62be818aa36f01348a541e5899a0bac0f244b3809612ca8dac3a707c10af601881d483770af40dd51b3806a467a8d8c57d203146be00281d6a35b00d42f082dd03ad46ae3d884da89ef13dc21245c58b8a46428d4c3c52091469e02f909e8c5318a411f44e78b8a17a48c2919089c7139c271854681bb03740df51a58bc61f428d1c5d50fa300cc3e851a1843e18722e5c5f50b95467e11185d7233b0b5c0eb519b80a242628ccc5cf080118ae21e862a8e2717fc17440dd8e2603728cbc2b9038146562178616a32712c427250658802419430b5191804a091c853518f8bc2075a8c6c52b09f9462e2d09094a313045406951878bae07528c2c6b10fae185a8c1c5350b291e4e01685cf227a0af43c98701037d46060b889a6a2ff011c2fc85caa2fb173c853873b227945ee2f181d6a2f30e941f0917786f209aa871c5e303a91ce601681be8e271c4c39c4c0781da0eb42b3900a88ef17bc603447188e214bc23b479b8bf2011c13a84790f35430e32586728fff0a14303908484db032413690e289670a143ff4095a1860252255c4b3095513b630584eca2d70d3c1f0462584ba18948b543e3878a0f8a8bac2ab05bd45ce30581fea2e30acc867516f847a16f285dc795217545b6314916b80ba08fa8a2c3c907cd41de2e38057004e092c0359077080144361b8817ca1771f548234c07a176417a074c0e901a502560138094967719fc8a24b2996522cec0818c069653041c0828b2883cb07948868418a2d309cc0f1516786da0c728b2c5d50819458e29b8598a2c309cc04e515f874e402a8aec3c9030d456e15680d2a2b317f48935157835a181c10080210562034a78fcf1f041e3c928a7c56702f1452629b8594a20f15ec0c450fb887e0192685cd0b1a1a151a148c3cb0521430e8329046a17742ec82350bda08e170c01587d70f1a44f253fc5070a2629fa846c5ed082d417e01f82730bde078a823c5c30c2d40ee3028424a06b44348894095888e02523cdc79b2185401e2ed840c9e5701b40104f218dea0fa276ac57b203128ae846808a8e2315740bc409d813a1c440f1479b8f361d1c0f148099e56083479047ff8c0e07fa3fbc55709911fc653d8a3f032628aa04dc03f01351fae2f790bc8fcf16fc8a447d38db2401a3e8c3f5229d1f3e1fa91068637011c18d47c987a643ea3e3c1a71da91bae36886ea8f7b159c82346e38da21b8a0e0c1a7038106ee0d381ba837f069c0df417382c205ca1ffc3ed07fd10161f684048f770c8481d418582c606120f3c1a903cd10661f7841883c706a40f147b9879e40d23c4c6d120bd1b7e36886de8dc31b443704403886e100a392c7890e491c6e3c4871a8eef1f243bb47a38f921f1a3bec7c90f451bfe3be86fe8ec71df43b146fd8f7a1bf23ccc7bd0f311e863f387a08ecf1fc43b347498fe21d223bac7ff0ee91be63ff86f88e1b1ffc386479f8ffe1e7a294c8090a51016640480588ed320243b447ad8fd61eb2001c7f70005167e3e9859e8f6f1f442cf47798f9e167a294c7b70a511dde3dd85288eeb1ee4294436b8ef20daa3b9c77506d51c2e3bb836a8df31dcc1b540598e160162001c6f900051bf637e80028dff1bfc001512982ce44a28aac605083944b6020912ca2a7157486a51018a2e4402889c04722250ba61fb82e8a1db06ac87650cf8dae433a0dec5c90379430e02390c2a13f0fe484f43eb8daa0faa8a8c3c7209d107e028841e8e47059c39140d382d6034a343c6d70d0d08fe0d7823e83ff06b40ff41fd835a07f2220c3f9088105de0b3817682f3059c0bc417f82ce05fa0ecc1ab03b1075e0d581d683a706ac0e941d5835607520fdc1ad03f518ae36c862a8dd31b5437446e78daa1b9a15bc1b1056d07460d581d0831305a40c4418f82d2063a0c3c169030d1bb636a86eca0430e84810440d87ea1032843c04f210d41ae027906aa0f7014c83d479187ea1e428a7c463081945361bf837906291c560b889b888430444010426d813e0082134c26906e209b2087c0430352043c2108714880700ac20150bd841e42f28a5c6052129439e1bb836d21cd0b4e2ed82d2a0630f2c81847478efa1d1a8a4c2190c2d451e181838aa28b180c355510f85d6443a85ec1a904ea42f28a1c137002e02c28a0c0630161421e0d68311210d44fe0d6830d0c1607f23fcc1ad0ff104e6304813888070fb42e18402a1d7014c83e44bd897a43aa89ec3ed080507960d481e4a2770c3c3574203809e06b418882028b9706a42e55071835a0c34838513980be151a89bc04d0849)) (q (ReplayFast.packedGroup 6 0x418c24a819511f9334e0b6816b07ea008484e837b2562334c13992b6a57705b40b583f50042233484e92b98cca08a28c2c16b02da06b40108ca70a6615141fa847525711f1e10a91850f8d4ae61fa8c6f049623e42258c92a56f05ac0b688eb11d2008295ac2491979074e16c81d2a56707a41a8822c8c7718ec32185bc8c1f07b430752b1835e06b414352af8ac6018c02d854706ea05f2956d061005e2ef2955c125025600820f8c1f104514aa611d828ca4a70fd41fc846ca01b152c92946338d261a642de46318c6618c480652a7879a15f4096818aa54b15b461b52a3879a04640c352a18afa046c0c4529f8afa046c0c5529d879a04a40c3529b810e05fa911c519244526b64d6819513852a36288850b15194a660cd8850a52f109c7145295886a39e25bdc1e90515094659e8b7b032e09445415293896e11ba806d00d0c2d48de3118440a3970ed43744ae18aa2472c92f425184a22cf45709237184d49762b4925c977b15a45de528787220a54943522d86e20db40f5922ca52317840ec4c0b8ad2302a947c351184307bc112428f89123082145c28f06f20a2a946c0ef225149ee1d6927a8dd7152c51b86eaa50f08cc12952818c8e11b2912c0210b6e1102911c0ef098548560f4914d051147de2eb81d8a0bb15748144c0b81da2ef2602c08120c12ef61da900a95c309445708c2696f709446134ae195c22824594c55d093214742ca853501de131426181790066177c040840c95c347dc59e4acd810205e2562c0b905192666346863524be40b43fd88010ee21d9c121425193322cf45948251244628224fbc51d0b350bce152922885870f1c144425782760572128d28104ae2ea4562916b04a20fa418f835515c109468b59287078e0f746258377058641744fb8acd18162dec5de9263073e153419e8233052630145f786eb0c6a03b440182df0ea206cc12842c3a2d64a1c1e383dd18960ddc1618bef05e627dc56680ed242a05dc16f80790bc20752179d16b170e48946268bcf073e08cc14981dd251a1c2c7a282f303f6013c781528d852607747b98f452517182c0fe5287a2d60f84824831f15c32fbc62582c3832a0e5c570928713ee2b346058b7b24c615340da8c050dbe18d440088030ece1d44161528980ce05da943c19515c20e5c1529287058a06d45c352878ece200462692798a9a1e22570c68d02f62b8212bcba9158a49e437883e906aa0ea48f5916b0ad24184805927d00ce03543168bcf17de30345c3829304ad2b165628ba8a44f1ffc0614ac5a44e4a1494383a707462b12943c17b24f1489e91392858dea4762913cc4b25020d6491383b707c1489e93f835924d245ac6268bcf181a08cc1529226a50712940695281874e49e293fc3c7209549f61d4907297db012c0fd4ac5958a06545f6527b81da05da93ccae3032a312a93bc3c72091495e0f581f506c12ca659e8b2915c60644541524f8fde4082594ca83167a495c50483a70aba402c59486f30dd23c6624c924e96530e9c2ae900b0dea12641f3859b0b320f142bc8135165203ec25c86af181a31345f78c490d1a1a8c78c52579896066454142c385920b1406a836902ee019c12a4257872e0a9419181b50586495c12b52758bba074a912c6d118991c2e1e081630ee61c2c3b68759244949ce0ee827aa4e30aec0b9505ba0b60b1282ad25f20aa05ca8ebc55723ad49be1b482c4a4db07a4144526b854a0c9c16252698de20fa2933c1d324cb17842ee86eca4c702048345261836a0b1292fc6350aa21b8a92ec3b520e5496e2a886eaa4b30ed40bd52578ece1d3a92ac3510449090e1b482430589494e21d8452a4a315e42cc524f8972166a926c1f521c9492e322863d0b7949263449020a48f0cd4855499993322cf28b5c3c522d548663469218a48b0d341f047f38f461fca596c3b31659490e03d806f0041490629b8472a47f40540c2523d8eee201291dc6a30f7548e681c86dea46f066c625523587b640ac370444d8efa1132919c083018948ae21d844ca4330a941cd9218a4530f042ba810b0d46061417e91fb8eda1caa596c55b16592a062ef840c938b181c0fe49af80960a324ccd1fb184e27140c98999210626ba53ac3b1150127168fd89c5184e0ec48fb49c5a3f6271453a9229245548c625180d2a45f07d4916c0a5050d48ae8fd8c26a4532a048fbc19315c52cb63778b2c95bf1bbc9044a818aba472253acadf076248a453a819b15012b7e8fb8ad303362b7a914d1f7245205ec56f5229a3ee066c0bd8ad2a43f01fc90f522782c61b442a6839b0ee21fec3c4522585f2060c13d521f82ee09ac13280eb243547ee50491fb243e312c911c6f50a3a4822910c5770132061290fc3a5032a05ec571521d84ca486e2ee81d6a4330b1c3b388010dbd485e1ac815ca42b03b41715213874a47aa908c49f09f5302603f9060959b30240ca8acca41f1a24171520d83ba0bea905c07f02ed482624c859aa40f15e428d8596a40b020c901c495018948068a48472a3ff03d417151fd809600828fdc9c515052cb63249072946f20144fdc7a30b0d271609e81970322066450489fb1389288e325808304d5271651189c50aba30924fdcc4b15c601fc8e049c5946e288c8e489fb133327140cb8998946f0e941d88a2394462cb40ce8193146d2cb653a81911659) (ReplayFast.packedGroup 6 0x103c39a400380d6013c63d8c6f191200f463f8247004a000c63b81bb0cca08ba0ddc2050442328c25b85c522fa324a001c025048e069c10280c700061ccc4d381bb19460884647479998de322463f824706e60e141328097193602fc23d89e285af1e1c0358151009e31ec20a8c9f012e31bc644838506e6059c1bd81690176060c85189a305260a5c0b889bd138631dc13282d707c11e1e0358151009e31ec20a8c9f012e31bc644838506e6059c1bd81690f3207ac14689a90176060c85189a30f0e05c463f8c7705ae0f8464783d913851cd664986610cca329c65185c50e69272e2e28ca2935301ac0a8804f18f6025c0b48c9b017e11ec45fc18313911e660358151009e31ec3a2c09702d202ec0c189be82a3105464f840f012e3224035838506f6320c143805504e631bc0b38169017626a44df8171032231dc0a88992882b025c6378c8900d600141c2816706f602ec3a2804f19060a1c13984151352334c107820d02e2328c647919f18ed1d16281840f0a7615040b48c7b09f6060c26989ca882b01ac64485f918de015c01e916922c21d1423d847f0f32326c6558415083244442668cb30cca328c3618b3b195d105621884148e6f169c2d480208e1f059c0b488a310a6064443f469190de225c0c888be857f0afc5ad41bd86ae0892035c06b194606f4343c669196d0b5e0b58167006a0b5c0aa80fe815b2e8c55a8195161101ae0de80ad0cc201aa2e2cc970856324a035c1bd015a188414f8c89070a05ac1b983810a8205b465d83f50bb642741328c6f18fe326c1238025042a171421784390e6e325c64f870f0c0a46dc81d8c73017e13ac035881b088616f432686910d0d02b614f816b02da2eac056909d1977326c21a8c92815b2eac644816d02d231bc6558c7f048e08542e287370ec232ec14e8c7304de03140564bab956e06f25cfc38506f605b40b480b721220ba2585c0b701752ae62d9864c956f19b465b49e1808e1faa4d3c2150b89229618686ac88c3176c230840c903f10d404a47dd9176064c49d47d382d605b489047638b561932209c16b06f60e040b481330276054c18a41bd991206f4653429f82d209420dec7d3103e0a7c6378023193e1d8c8a58c970826112c6608c930b9200dc63b81bd0d621f5c3328ca3042a17b4218861688270a7c40f8373070a09ac63787d32296325c64f824b004605b40b487dd1982324c01b8c77037a1cdc387806b18e6104c057406b80ae01aa3eec5450a660ff42148475174d1d8e1258373070a09ac2a285330ec51f4e1b9838504d631bc12585450a661f4c3b1c4731936112622487628fb3109c64b47d386e60e141358c6f0496151429987d307fa112c23a81691616059c55b837306f606540c98bab173e16441f347d386e60e14135881f053e31bc12581671982324c01b8c7702e2104c4d34787842a10563328ca2837b17240d9824b037a07041028cd3042a0b043038ca3220632ba209d14b192e06cc125816702d209440b880bb197e2ae41378285082a104c6418cd303c61e1c0de4763818a278239ac44b20ed10063ee873508010a7e3ec8205070a0dec45282890a6614ec2a285410fa6207c005800d07020a7c1fe8cc1042a084c6518c8f0c0217543fc85bd22061a1a14fcc6f04960dcc1c2826b114a32ac2a281670a6605a423a8c93226a112c3ef8ab716161d8c1378193053d1f66452826f103e32ac3ec8c6e8ebf1ac43af47d984960a743af87d90d6244d40de8cc1992600e463f4cbd8e6e1d8414e48a5914a31fc4528cbd040a334c10a81ff0c02328a65ecc6f114a32ac66481bd0e6e1f6c3b08cbb226a05b40b48cbd016e337265eccc9103e00dc0b68169016e0dcc1c2826b02ce334405d9180997709dc14e48f78c0207fa452c5330a8a05b40b5909d08ea0dcc1c2826b18de092c649844b1759207e644881f1ac6329a40fc373070a09ac40f816d02d606ac01085a703b233140b3837b02d222a46928882903f22941b9838504d605ac1bd816d197a32ec66488f719820a240d6802107ea329c6618167110605a4454881f093206544804cc19992329c95b816d02d202dc0b5816d198206b401083f519f9332666b92b5199132ee65e88a506e60e14135854502d60dec299816d08ea0fd401081ad051232fc66092b719ae32ec6644cd7848e092c6894cc1998209dc1398d2a9983151429d85330a82335c13a8cea997f05b40b480b6997b22941b9838504d615140b5837b0a6605b40b48d431982351c6808cbd049a11d41fa8021035a0a2468d92b704f202dc66c48a5914a322265ecd01049a05ac0b688f7089634dc1fa80210b52103265dccbf197632f41398249256d33160b5816d1989229665388a51ac7092c63748a586e60e14135918502d605b4452820519a633160ea81ab0b4e0082452c373070a09ac8c28ca7114a14cc2a2847511ee330c0b5816706f605b40b48cc5035600842d388a91106233c0ec8d25a026064c4794cc582d605b466280212572233a662d2b9119923de0b5816d11ee23e40104cc3998a11242228cc2998b33142258d6299fb05a447d88f91152026466e844b1975334e63f8207190522961b9838504d605b40b583f5004216a48c285450a66103423988a52576085410386651a4922960b3816d02d60fd4010888102d2229484e8cfd19a6))) (q (q (ReplayFast.packedGroup 6 0x452e1bb920ea27f044491850fd8a32127c87e502f82d60ab481750ed815643b2899c0f725354486101822a8f5f406402d902c8c6f1ebc31b511d868a0cb4538511387760ef458d5111a556062a887c43f205943b60548020a1c7038401050c58316034409b50bb8aa2155457250a5855a0082851c9a905cd42261449089051941f6805907d02f94246822916f0715422e0189186a0c70eec83150898096080283ec02f011d41de0be900b005e437a83ac1c30451418e1dc8bc0a0bf0abc1c54dad875636b2816c18b20320124058500d802e04da6d9c061047d36be0e582689b5b099c165c2cb071531ee2b18c7a9ac71d44943474183861d0416f4cd1875a33426a3c53d08d9350e1d6900a9a6f070c11741cd87560734695c23504cd349632b86590b7902761e0908a807f00fc04e4d1b82ce4aba2e6c3f92449090e1cb8242837f17340df4a8d8a2a2a32689c49f2445340605280c299fb122480644e7842a139a53fc51114fd01660b280588e1b05943864cdd805a46620e9c5e103a53366015850089ef181427b4cd7873e497a669c3b1239133462b191ec89db13bc276413987ee04e2664c3c91da933161ca902c8f7b059c3de47b982d21ee2661c3a702f50c062ee8300997700e48714cb38ad2472a657c03921d932ae1e4929e993f49bc1274c978af614742cb4c8f8f220b4c1324c7f82fa4ab40474c7ba01605f402d908098ef07a48724c73977e16f436b82af205d311e03f927a977f07b432c9058975702049464b3b86f22ade1b6826694ef0eb40bd4a0780fe03124d7c6f120e922ee2bd86f50b311e6e1e591c48f3304641e683128f274064128474186fe0dbc0e182668b8b0a24146805b23f914ee2b3817c860300c413181d885ff0c041b382fe89fb36b46d7820f1b6511de28a85130a1e311a234c16b02da2eaa232c4eb0d5d105e0c88199136906fe16081be8703001484a429f809202da14ec1931855000e653838506f60e040018c89193e119463985c519360a7414f8c97223a324c219841719060a1c1398bcb08fa14ea20bc381193e171464d829d0006329c14f8c97223a324c21983f7135e1e64657802f18fe31dc3c984fd191d0a7e2e28381193e326c216829e853b171464d846518e60e0464f8003135e329c6518439053a325c23d80410bda0b4c20b90bb19250a761c08c9f0b8a326c6518439191211946398003135e329c0b3816d07ee1e6c3cc8c8304e611dc82f8c930e8211a43b0809304820a723cdcc9f1936328c21c8c89000600140198c9308ee281a2e2cca708ca0e141bd85c50cc20a322e2cca70cd617142328c730702327c6448003135e329c6518a77195609dc2f4879b192e0fdc3cc8b3b005e324c63b843721791e6e218847f179517162328c730702327c6538c83007e320c0018c89167619846498cab0b8a19ac65145c58b8610dc3f5453b8cba32aa232c003194e14ec00285c5017211922e2c53b009a325c1c08c9f0096320c64489af194e326c216879b1956197c65b453b800605a48668381193e000c4d7853b0a6605a405c8c9b0b2a16142e28c9308660942343c359044917160b5816702da05a41fa8033213a00840d688e1112a22ec1128193032224ec1ac886c870317143438ca30e26329c2e28687194619ac64d84bb18f632241fb838506f60e04639865d19560a3423e8277213204e40298cb3063a2efc64146878006329c169829f156e32ea2e2cca702d21a1c00182d30b8a0942343c6871945330601685cf214d1a1e3438ca6997f192c0464bbf85ee2efa657c21f135131be00a90c4944306840cd8a168ff3065451044fd8a820014653853b044241ac32e87f909fa41f25d5c1ab0062008259dc5db0fa129de3308ca6935f329c34382050006322465189a9042a31fa4d4c03113511fe61c2837b227e26bc3fc4a3b99a6322245fc47d117d278e4f18ca2940f422464149e39906082c63f49a98bba098c0ea49a79172064c449446588ca43423e7d0a513191cde0b5816d0e6d03762e682c101b91e660b5816d035a014c0104787805e024a3a2c54502ce14cc0b68091011600cc236409d84f217d423e809c8e6b1124598819114ed11260ce81931475105600280b68637065459742d7809602da0f1cb811562064c58041bb939a06444da41518aaa0e84370402584e62d62001c06b007a00141c28373191231bc0018c73009600940dd826b194e092c0a88663196d05466418c89070a0dec655828904ea0544102809483771a1c012409584ea44cc2e5402580d6000c639804d192e012c64185f9009231ec6378c89007a004c651820f004a09d465581bb193610bc18d80951966324c30181e30c421f3c65785c1232a1f5405a87952226443c20c41e38376326c6448c6f0a8a0e141b9853304d6329c239824b089106ee035800318e6012c6418c8918de009413a8cab0cce32da012cc730096320c6448ca3041e013464b85f9007a00140f187410ec20094653829f192e10bc2e28461193505468c38cd316b1000e0358003192e014463d8c8900a6320c139837b012e0e141438744804b092c14e4003812e054416b8003193602fc3cc847b043e328c2178a0680070b5c0a88c890f0e09dc6558415193e103c1f78c6f00ae01ac002838506e60e04001821d004a178c23084b504d612dc17181d8804b) (ReplayFast.packedGroup 6 0x8648525387835e099a9c2c42b1c954e0e505848d14114e063168002a31312948c4537f8c1a18ea757c249048e3aba63fc56920c2016c63f537d8ba6175c17049a386a61bda4c6c9e713de0a545024417882e263c0cf89a2882f105c0ca898ca6f727449bcc199134108669bc820f043237f29bcce07041a38ba55cc5a515714dde2b3846ca6eb059c37b86b30ad2151a51ac1ab1469208641082951035308e2888c22855b01f401040e9855a03a2958c5a90b6e19328c4c2ad23111d8e2d08762a3cb1a5486750e389624792510ca210336068454a4f29915a06544454f1f8336068443d4a2194422bf254ec02f21c528d60d68224863728d418d8ad4946b066c0d08aa09443065455747f994421fe45108a35033e2a72510c1a314411fe60cc87f8948f0ddc1b682e693bb277479442d181e200ea165c2d105952026523832d1491085e4048f331e3e082c10b4f339012084410b4809901238bc1048216901320247994def9cce37bc1058e049497144c2888a4aa14b37ec70d82111c2130b6024804b256126b64d681a10336268a4efc48d0dd5274e4e989de95ef15342a58c2c93d34114852838a93bf27a44ef8af716b9483630a86ce837b070c0de453b810214ea794cafd162e0a4c5844e9f9d3e09347944c8b87720bea454c8b51152496c4624c879916321c3b84b05877e483257bc29313b1270e4e18af695f314b406949c38332068c4e14af7931e066c4cb49dd93ba2be414a8af693bb0a5c14c8b0493af0d0419589d693a7274c4ee829913a94dce1968994a6e319bc11444db8ada136a9b7c33313e94036007900c95c318d41cf8ae093a70a5414b89d293bf0a4c4ef536d8ac6334a9b5c575021606129b4c3bd16a94d9e135803524354d9665d927521f211c2151c18502020a8a9b1c34f07d1295e588819114ad4d86548935f96aa0644579535da1f207440bb535b81de05fa9acc5e10d3d344e2b18d12a6af158c0be53558bba0762191c32316fa2dd41908b80a6a702149a8c0eb02ed4d3e1ab81c9044941ce2b09072a69b06d45c0534582c2058c55351d18ace03ac9a24c77822631da815d02b215544462be9110a21315f488446e7a3a249d4373534b84f23d2a9a4c1010f754d1e01a8264a68b021c0bc53438066437a8f8d1f1267142c630490b0a21f14dc88753238b424c8a9a0c3c118354cfe11983970df14cf62a88788a6770e9c8a2533987361b8a3ccc1e906a21e6299bc1c704d1490630d9240a5c7140c0ac42a386d20a8c971827aa66b005c00880b0a667102401d42fd864a0bf2998c55f0a8e4cbe22e84c8a65b0efc8ef46818d021a7a342c685094a0ada989d32d26262fa2996c339064e3002995c2b306294ca615282c4a64f07a41e59058a64b4a7c35742b58dae0ad41c55245878a4912113c1ab035a089a991c5a30cb5412e1e4904aa6430ac418b531f87924c761d283e6a6370ee460d531986e24bca347c6af25f23dca345c68b0d1e167a98bc5ff0b794c1e3449306a62b0dbc18b5313865a2f82096c3cd02594c461e489ae85770aec1274c77856231da030c28300c1446e1a683e88dff0dc41f040db8232446a06bc0d701b61bfa965d2a302324b2c3cc530f83ea0a1a986c26700624c2e2eb81d6a613044c918530783660b12982c5a10d3d45ee01c917a866b174c34f432386462f8419a8c0086470c8c1948be88e431c84163530384d6099c980c031231d4bfe1fd83f509814bf6018802f05bd4bee60d92f98d4631a297bc3c7135d483e978920f011d4bd6171803505c14bce146828900964332978c00f000a023a977c01b001a022a8cac1c923294bb61d7869b0ac21bb2975c3ad01da0af493d445188a21df492d511da5d6447460052eb98760cac54846dd8746431a172c23b00ea43ea122c2450db9073e0e782e4a5d3013c14551fb835e06b414450f1a3f60be212ad0f104a94b9e0f6828aa22b1b6488a52e58252048c01046078c0e013c143505f8dae417a303c28d050e181c100509b8abe426a962cc1b172607745ed4629a58a32ca030c0610c5144ce2b383ad226546661d680f723314b8e0ed8312857b4b8415e82dea5c30b7c2f082e28e5f014409b436b8e5e0daa96fc5650c8e1bb296ec04902614b6e119824ea5b3180484252d7806643a296ac57d031d4b4e1e49018a5a3157c236412d8afa04b40c7501187924042967c3bf18354b361e49048a597489418b52c987862d5210bcdfd1bc6085c70352c78a7e14c426152c585b62ef2961c569177a0b6c37652c1a586386a8e4d1c925822e02926c11d24994b0e6f2820b1bf50f961e483e4a5830cc41a38a70a57f003c0fd52bd844e19a41f452bb9cf208546fc52b78856392295ace0f1c4a083c73c52b185560c4a957c1dd1bf532fe65f8264a537062c0249018a4df0eac07b808502ed42a68549020a4bf323464882191949490630c85bca3db47b470752258c16012c0ff52238bfa1ab275cc1051d71483e0048136839b19140e651fd800a07ea27fd28b20f607ec02784fea3db37e41058e78a39704ac0c451c9a3920d041958b7ca39329c41948a4ca38b0e5436f519f8c9609a28ccc1c905bd465607882de87d7191c1f551878066130a8c2c04902b146060a9818aa2fb03d4156913ea2df07dc82c51698a5649028b0c6d904720e2a210c1170841)) (q (ReplayFast.packedGroup 6 0x4f646524d8f9a66363a8bfd3d9217b497c85ac03d03ca2e1a829c035233934ce0f291ad258d27ae6d091ad19ed1186699827516d500f6230803d0f2227ac9ec8d73993a109c64a403d88c200f40f2838706ea14e41be8d731976347c30085fb133a288c8d182890f5e02cc64c838706fa0a2464e8cad191a321463a82750e8d40d633783e69ae711849ec8d5383ca150c298846f135211b24cec1e50a8614c44ce8cbb08de19ac23a499d870e0dd4325826a88c311846524417993210ac64a41bb882e06ec4ce4cd98cda0f9a5b4d0b51939118601e90b513d610ac2308c9493d700f464c473da79a1cf23a3c47b13d51cf66b684271afd178e35f86b71aa633e46b941e78d6e368201ec1ab007a32542f1853907ee14c436c8543071242c465a860d194a079c230c0511939079e21c81a9994212d4029c6b7196101460f28039197500f639e81ab007a087c21b8c850dae1b641fb85bd0c0a14e42988543071242c465a8ca103ca0df41c1841f18fa0c7417b8cad190a0e1c1be8289191a083c230403d8e7a10dc2f085dd0b42170c1f682e9231600f4028805318fa32146508ca9196231d42f785f9195a187c13c81a909d632d20d4c1a90cfa0bdc2cf874703cd1cf6652860d8356175c98b446184ea2da216ec6d70c121cf210fc6d90dae0fdc9ca41e585ba079410e821f0db21b5c0d58ca5192232641fb860d206a16f216eccd9192a11840f2821f194a17b410e8c91040a1b5c36a86c519624d6416e90bd18f140d62f093d499b3079410f8ca5043a324468f860b27a511860f2821f194a103c10e8375070610ac85a8431192a32742308ca0934712dc9ce4461896a12dc171846092530dd41be87e38b220f8435944f58dae13d20f2c1e5190913ae36b84ea88cb10ac66c41e593461f5405a81e5191a24a41028cf919621adc3618cb519421194175830f0fc631f2232c6d708ca414c64c917f1959268e0f289290bde081436c8543071214e429886d5035640d464a83f50bc633e465885c10d6e1b0c30b8cb5194232e485890b5193a16444d18460a06b24a42f7903519621b0c65086d70d6e32d48d2842b193213ae30484eb0d5546961029046a06b33e40f24d6b8d6e39fa230ccaf007300e41c3837508c133e636b86d505b24d62494c1e5044632922fcc6d9070e0df430291b7050e196a230d1a508c209aa277c6d70d561ab426682eb206a112a0f2d3d1192233e40d58ca50bae13bc68f81e5192913be6428c8d070e0df41c185fd0bf60c5465a82891ad632b20f2c3fd262e326464286d90dae16f44948cb503ca488c27786aa83cb17e402382050dae1aac0f286ac925332141be83830d420bbc18a89291932109c64e93d98cde32e298bc6d90dae0fdc98b53d78db2150c1c485390a6235d46b083f721614f563628cb0a7a71afc65a53d18c2208b267cc22d0c3233e26b5c2ef178709d45e14cf983560e0c1be8313045a175c6b586d90dae16f41c1837d0626321465a893105de0bdc67c5223994232542148c989ad71b5c9114d5da7a235ac21a8d7c9ab335646ae86c51b49356635f8d58a7a310dc21c8d64a79f14744d64b359b12280635f8d54936b1afc6a949ad935a2734500819313691fc63fc87f1166a065c0c88ada966b2cd40ce8aa6a79b4f3421784351ac14f366bb842b1ac94f2e30482e8a7932a0c0ce8ae2a14f16843554d1f8db21b5c0d583f50bc616f23f3c7e71a3e354c2f790468fcf0fdc36c85430dae0e2429c853103561f9c85885bd0c0a429c35f8d74a14f445c35f8da29b3b366c88b8d6e8fcf17742f087e70bde1b1469747e78fce1b146ce4d598d6e3562755c5c30b8235ca379c3a90de53a9e12490a69d273aac2158ea68ebf092474942a18ebe0a829e3c3a702ed4f160c58250a78715ec1e4818a880b173c202530185b24c0289ad1351cad4f067378e65085a395a89ace6f0852391a39fc04704ea172c39f829aa183011c04a444b8bf24302200c44b004e100489a473b805a1cea9dfc55f08e94ef60da833b1e494eee1d39356a15b37cc71882091c11101685684048e771cec202511187924442379c6f30dd1405e2ab8517202d41b62aa858720da40829dcc3a90de60f9a8ffc2ab069647fa8e2c7ef23894ede1d2916aa76b153c4dc43eb87521bc41f5463f8bfe1072315c63f0c5546be0fe81fb0b4246ba06dc34f01b52e7e8db8b9ea6d70f049b54c7786a231da1f2c3a707c944fe071913ea177153485d4c978aae325a0dfc029037d13de02884f6a7670e14001862d06e609aa4ccc39f133117168fd85c4993f0e5c64f521f8762487a136c04904d93d5610a82071ea90ad60b582b4a7634ec443e819f10a14ec60ca819910954ebe554819f14854e9e9d38a2f033e2a529d6c3bb07722f0a9d5c19911614dfe1fb81ad26fd4ea672c8e3b086a399a9d3c195033228629d2c39f0dbd3ca61b683169e3f3c7c79442d183960b429d1c00f000a024a8c4c0e123114e862b8856d16a14e7e25b92d0a73b12d4171539b8ae227429ccca350c394e5e007800501154e5630685bca72700cc20653919c4e10ac71453859c764e147334e1b9c36384c2158e14a71f14f429784c4a71b0a644f3538b802e00240475389840e380a9c3c1ab270d47962b486ec882f160420b40e9894603a2157c2af23c9429632492ec8433) (ReplayFast.packedGroup 6 0x16d42d3800d0036212c3f284ef02e2207c049864d1d6a1f9c0cf88570c6a21ca3f3c97d0c6a2402277c89711361f9c44184ef11261fae24486ea8fcb212c2da85a70fca226c3f3864d110618d477747e59096003400d881f0fd6024c0cf87e51d19212e4b08891033e21923f3c5c1103e4c7c42587e7112d21463ca88b1033a214240fc5c1103e21bc0ce931f1279207e0d0819f263e217a3f5c901001a006c4b0809300d23a323f3c1a311191f9603488568fab32e465b90328f5b218c447819f12a51e5e1fc83f525011e563ca885f032222323cac1970326212a3c7c015001a4344035478b92d6496c4844761800234546c88d9b1996139c6a246f388c22562360c5110a2a21ba35cc3c923611a467c18f27049a3a6a31bc37904c9185e1e390b28c1b0fd4306842908623f3a306c3f707ea3f0c21b8fe48bf715ec2ae85968bf31724753404788f2187c02345e7849233022f1c3cf253d011e2f980468bc314ac80545c1a7621a42280c2471d61118623085010cde17841fb83f50b8213d621484311c79118623084f4880b00b420245e187ee0fd49c245cb882230da2e0ce370b7f10dc726450187ee0fd489a44f587ee0fd471d8e4b084e3962277c56f112513b61e7901889671564929448f8c3e18da023c04704ea1f942e5446187ee0fd42308e37085a38e2230c43308523922225c3cf0315111e19f924e8833163c2c5903288070e8c1f3440198de02c21c4c66b04d10c1e183914685b30e9c8f542bd8af6165a14dc3a718f5087e8fc932483cb064c0ce8a2e83c71e440418cba82833b240c18f1080a3155c2ca40419442078a01ec02d227900e62ad86f2800300e402080511afa000468f81e522f605046aa82d91b0a1b0c35c803c82831b04363803d9b1217f46bf403983ca00048bd83750706268c02080011a3e07948bd82d9007a182c01c90b700a3014400040398002347c01e86010082079465d80391afd00f602080011a3e079465d803d070e0dd429c837d0072087c6bf85fb05121e444ce8a2300ee050210fc21f008207940008cbb007236248bd82d90d6e361210fc1e5000245ec16c80011a3e180c2fe86090082079465d803d007234f46bb8d851a4235fc6c185c113c108466bc84791b35079e69d8d4f09a234fa020c0010082079465d8ca90c961e420a0d02d04a1010600081e50a8618b42428791197614c42398083007a2822015c0492199000601580410056326400081e5035605040f38ca9192a26a42ee829b18e2087c64685e90422321214dc3f70002079436c86d7035626a42ee821f0b7a179c3028ccd1a9234b4108c20f103d079e0a083f7000212146a9803d03ca1b641c386d706fa06ac6c88d6d13521774663821f0b7a35042238d270c0a364c1448275179105060a083f70db21b5c0d58ca5195a18142de85e119621adc3618cb509d632820a0c0010c9e18b42428672800300ac0008ca50083183464c4001800201046568667197100060008c8c804f497c5c34001992a01040a080270b7e00f40f2840103ce31c49808cb100021e343eb911700a61adc2328cb4800300f40f285010d6e000465a87eb20e232120f3c611217905060158c98804f00ac64c860d194a0fdc36c86d70356009c30285bd0bba199c6cf40b5a21617e2013c02722163234029c20f1909009e013802b035635bc2ee85e327ad009e1fb803d0db2150c1c485390a6206ac01380531b3a445c2ee821f21621f9c6d18cf903cd014e01e91171a91009e0138d450cda3542013c7d5016a1f5c3c683f7007a079436c8543071214e429881ab00a6366c4d485dd199a087c85880271a5a368c8828cfb083e3634201850113d5014e885838706fa0a24029866d1951014e01e81e508c101060158d770c1a35fc020802b1aee18346bf83f70db2150c1c485390a6206ac2f090b119f22cd2020cd850d6e1b0c6c484eb1af900ae020802b1939010602980410cc632e2020c053192a010422381e5028226a432f8cce828332540208445195101066528053007a05040208c74828307942598c85216a083c646404188f601043cb87ad091d014e6568053192a07944d48141088e31c20a0c4790056354c01e8c3e80a700ac6a98c950ce611e436c86d70356175c02989730b79014e23c8601007a0e1c1be8c3f088a111c0298d291a8a0a2413a8bca80a707944d480528083010423d908c80a719a4667402b8056140c298853f1a661302015c4190056462c02986c51aad014e8c5802b0832014c20c892880a71b146af402b88324f6492f814127b210646c58d950daa1b5c0298d97042236449ac81e5235a35b401e8d4119ea00ac2e3913d0f1e1d843c5879506ea0e0c6cc85910d66199c1e98d93080244b46638ce5057a090414d826f04ea489469342118cda36620a0cd8f196200f40f28b870832014c6488211190a07948d685e1007a1b6436b81ab196a31e4276860b09ea31f42de85190282218a20cc05327b200f467c844b1b2a36942f68eab08ca34bc20c87d50c2e083c6a5441988ca34bc02385ed0dae1e5420c84cd0d56180c6d089e11a95112e0298cb527b232942258c8508cb1b5c30588a4889733e4755803d03ca32e4333844b191a083c4f084ef1ae21684232905319ed112e29c837d0f161e5422584cd0d5e0c3c9e24053a2fe462c67c8052a317)))) (q (q (q (ReplayFast.packedGroup 6 0xdf481a47618ec219bc6cf476187ea35bc1fb8d79003e364421587608e7b003400d80b9011d11fe36a873d0b6a169c32680010f5a20b44ae88f908fe33544758cda91f3000400f8d171a9223ae1248908905b007c1c3837d051a366c6748d4508fe09dc48747ad87ee20b239ec3f70f5a1cf4416cd7907ee00046868ce1003e35ec1c3837d051a34ec124827711d51eb620087ad07f6007c1fc85390a6233ac2f983f519be110c678800119aa19bc6728cdb085620aa3d6c973003e11fc656473d88020dd41be8cd88803007c1fb882d1b0635dc2008ce308fe25ca200c3f7105a35dc1fa88f9080235cc3d6440187ee35dc00f8d830be60fd46b280011bda16d42d3853107f211b422183750b5e16e400d840123d619a469e8d7f0e7a20aa416c8f9096626144b9848b105a1eb64a9837506fa12cc1f082510a720df48c087ac91f312cc4c285b50daa169c326801f07ee24f44ae89a311f2269c4f082491a7611e46a449e1800214e4298801f07ee0fe41fd8d1708f2342a4d3c0011bda092469e49a3891232724aec96f12ba18d447d493d8b823602259c6f50965232e1c38c3e89671bcc00a801b0966163442388cb24264c7c46c48cb8966156c2d3801f0de616342ac85b5112122d62178e36896712cc24c8846896725cc2cc85790b5e16e425986ab119624c445a48cb869e3c8245ac01f07ee3fe480184791fd112ce45d84b310f222840c888ca8fb30fdc1fa8c9b0fb2324a3a3cd73193112ce0b386f3003e16d42d3899d096640cc2c4874714ea22a4448c64d0ce91d1e0b384b3206615ec37985890af20b641d385af07ee00542dc83e7078a1aac84289311caa005400d80b7003e22447cd8f5f1dae3fd413987469123005400d80b71b6e11fc419460d9bda4e2470b44b3874e0df41f3401f8b6a16bc00f89850c1a12cc37a893c8967252c00f89850c1a15740b389a7206622443ea801f130a18342ae837502fa22d40008387001a006c333865f04ce12cc04748919346224443c49a7912221e400f89850af6252c4d1c1971195224600f89850a3a1bca306c60d003e261424984b30c96197c1fa83f90ab211bc97788b50cba2f24128478f8d3e2782306c60d1122007c4c286f50de612642c685890f1e40cc1be837507cd25de10382151c0d224600f89850c1a1bd42da85af001a006c32d921301260314423460d9296211c44888b504a2007c4c284990c1924de24c80c29123211c44888b5803e26142da85af23ba196a448c251134e121c44881931169236605b80c2911b029c096456592ca268c4ce856490d7161c128850308c11e2e1a7915087ff12e416f401f87fe25ac00f8959091a183651186631cc917064b5848912e5007e00f84ef8ade25ca00fc3ff09de252c00f86670cc21704332860d0f821ff40d081a3108e228443c925d188e1e2a306c4850b0e18344ac44ef803e0e8c27743e387460f8a2e0c96524ba268a00fc88d003e21e40d1894a803f223433383ff0b4e16e41f485c106c213bc1d4869f003d13be33385b50b5e47ac32d401f87d2160400f800d07ea0db41d390c909de140c26345c18b02007c00683c5135e0f9c1d380ff0b8213bc953886a911b19843328667111a23642b0927c924b3cbc79f820f1e4523662d385b90d3e00341f4835903ae0d3c46c898b0d1a249246cc5af002a08041fb83f51ffe3f447f38f631e8210ac10588d8911b1984332866707fe22344a585a70b721a7c479886f87ea0fec077886e911b4974510888d11e70684450488d801a006c04983f707ea24dc44688f300d224cc7498eb2927b0b6432d43ff87fe254c42348e59c8e239472b43ff87fe228246ec3a5209520ae2e1802d042a41921ffc93d0886169c1fb800d07ea20ac325865f0cc219747e58fd91f1a3fc45e585c30bda0ffc3c687d7208e08144bb482b87f20fd496888dd092e199c40a882b263e4bba4bbc1d5042a37b24a1c0a709d924f649e8485108e22a4450493d908e231424285b50b5e196c05380c2918b065446548a987f20fd449e46c5918a15342c387c10ffa250c45486eb033623ca35fc6bf0d8a400435d8fb08d8b1adc3628fba8d7f3ee480286bf1ffd23962158e7891bb0fe41fa93be919f0554264487d919e237437588e490a332cc25c8bbc8f2b1e54428887c90570684415493192621a8c4bb4c3f8002099a5e5c3f707ea3f2c7ec842b1fe12f2651192951c8d2e1e20b8ca4966b1f043fe878b8f16262a566c001070e0dd4133493d8ace24f240ac80f032a205242fcacd2532217a566c1a32755202e40a81991015250e49b819b11692316462819b1285288e1fa8a231cb610ac71c4a2387ee0fd47de92b71fa91f163d087c4890310442404a218766192483945658a9a152c4a18565126d27ae2c391ef0f8125962a6854b12c927861fa83fb0abe13224d1c54f0a962242435c5130a0e21aa4cec6f119662ef425c86f292fb0cb48544797836a0a647924565892e15943cb4961a72238ba138c2710ee1254e1fc83f50ace125c49ec08108dd24062d385b90d3e22c62b088a58de2192493e489b876a1a7a44bc35307d105fe1da817e90e7385c70984451c390f8e1a483e290df158c26448658b5e169c30a861d1ced215e2b38acc90970d541f4481f872a48e23f3c4c70d3e0fd41fd856109851f961e2831289df) (ReplayFast.packedGroup 6 0x41c3837506fa19a41448267191a32b40008c85190232a413a824911d21aea360c38706fa13ac1448c8d07060df425d831d190a1b143608cb48d8b12ec63e46c1995a0bdc5e146bb8c364c5a2e0c2490b7311145d645b584920252023ccb9193219bc33186690002011c6468c8109f3081c6424047993a32146468cad008e32a20f3c53f0a7213e4000838706ea0df433186690cde0a2413381e70b6a34846918d311a5a10b423c84d11885079e29f853909f234fc0f38d3d1a9210b423c8c428b6b16d42dc85c104ea2dac5b6841116dd17060008d170492366a2dcc001040e0a4c6878ded1a3213442168bcc8b6b00042da82071a1e345c68c84d104ea2e5a2dacb6116be10445b143ff8bfa1aaa068c0010dae0dd436a838307fe0cd2066c0cd01a20db480545a7801a09ac133805b211d13be00683cb046a0aac818902f02da4ecc97e8021185a4c3a1fcc3a100d24152056c3f9015a2af40c98b10855b003403882ac88ff003403c8f2a88d336ec09f8dd088c338a4717842f1c55106620c8a490672291220cc33f068a2dca1fdca2f1492064c50c431b801a11a4035429d86362d0c14e8ae487f30fe40ca819b15690fe654b81a116110fd61fa8a97033e28c21fac1950332286a006c3f507f22614379851d00190fe647984ee87ef029c95143f599a200342d385b902f6226c437400d801a211a108c0a7079e41fa0eac3cf23a9007e2be8942801b256400f898508c21b0428f81d508fe1184006816712a64db42b18851197240cc2e0856b0afa1b120eac01f08c2147c4c2800d07f20fec0ea93750afa217a0eac1d5003f1bcc24c86bb003e08441fa87d908310846006893310c60674447401f8dde1bcc24c816714ea254c20c83f50b6a169c326801f07ee253c41682111b010fd61fb83f50e8d1aee00f84990de616d42d386bb14ea254c42888908d77126400687950d6b15ec2ab85988b5f126406244ef801a252a259c3a102e5100675e934b1f39006e1e39058801b00344234015874a49fa006c401001a0e9400f85af22d600541e3823524fe422200ac00d074a10041fa83fb002a0f241f090491202006c29588cf0981006e1fa818b2302053c2634015801a005400d84b3016e01fc05d44b3914212cc462898488d701fc1324401908e00349b684b303ab11fc4c2400d83aa22842598985033e003443c4319878e46d20eac46b0ac633440ea85a7133a12cc4c2896502ce1004819856b090a16e434f92ff0a062cd42c341d58ac633442d385b907ea0fec0ea84c1133a1a7a0ead2630ac6059c2009033001a12cc4c2851f0afa202a006c6bb0b5e16e439e8cab001a1aac3d6400d8e7a32ac2d785b9001a1aac18c400d8b5e00342d386bb03aa13bc35a88190c3a085a35ac73d195624c42d785b90d6a13bc235801500361f5405887e70036005405883550966169c2dc8e6d02aa126c97b878e8fcf0d541e485a70b72140c3f3814f031614ac97f92f70d3d1f9e2d385b907ea1f9a3eac3c907ea0fec8ae901902a6053c29584c286330d3c08c83188f5b0f242d7801504020d3c08c882a8e7b330c277873c8d771aec277846b0b4e003400d87d5011e49ec3d647d58d7611ac2d3800d180e1eb60ec835907d219bc117473d896620544c246bb8d7613bc25989850792205235dc35909de11ac24284b3130a404c1f083a9102a32ac4078841104a20d4346856d0a0e41b22f6c54d0acb1e242838a3689df11ac2d3800d09de47641ac866f045e159493b81d88acb13bc1ac85af0b4e0054006822f045a07648d4908489df169c2358485096626141e985af092e13bc2b2861d0bda32ac35d86f110d61f043fe873d0a32118239ec8f5129a496c4aa46bb995611ac24b801f0b6a169c00a800d003619c4326899d25ee1aea2f6c46b092e0054006801b0bda0ea4378899d25ee451435dc093161517b62d385af08d61874259898509de125c242895908c2140c43e85af0b721aac2d3861510ca24c48d4834f0d3e39d435d8e2e88ff21e40cf88a088d711fc1fc83f525a217b44ac84b3130a11fc1f5846b091603144b7873d0c5a12cc4c2854d0f5a2014383895908d6122c03387d490574c548b547d5896626142a6873d08fe0fac2d385b911f6224c1cf8173032a067c06a88b910ce0f24824878e88d718b4001873d12b2118428184b3130a11fc1f584010faa11ac819856b1316153451b87ac8fab1cf44ac84610a0612cc4c2847f07d60fe41fa846f0a9213bc2c387c10ffa262c3d6c6e102a20e7c44145ed8e7a256423f800d07ea006c04585ed08e11cf623f895907f20fd49bb88a90bdb12cc4c285ed091620ca2f6c5ed144517a61d3916a88ff12cc4c285c10bd2397423f85ed8cd239922f4c90912d618b400f86750c6a1bc44c5448f849a091c7c5447f803e16d42d386770ce61bc432644018de614e4298840108fe19bc3ea447f88020dd41be8cd908fe110c1fb83f50e7a2e1c221800107ea123c69c8d09049223d2247c001003e0fdc24785ed1af6343469d85e91055123e2e380011b2634446a08cdd0492123a2f6c5ed191a00044158c808ec30004640473d8002007c1fb83f51a8a35e46cd8d151ade364410a85f3005a173c215906488ff10042da86d50b4e193423f87ad0e7a1d8436a83f707ea2e1c416c94d11ea18d44aa47ad86ea)) (q (ReplayFast.packedGroup 6 0x16a40d5801911c6064442988ab104623b4405864d012624740348e9491c706ac2d485bb0d3e219c7a048538b5216ec34f81ab01b23b94771883d11a24ac240bc3a30b5216c440b861d035a06ac47989772581205e46988e3119a205c480885291e70e8c2d485bb0d3e00741d3800b01fe06ac47988d311c6214c06c868d1dc923ce1d185a90b761a7c00e83a7001603fc0d588fb1bea219c06c88f2912b029c143485587d20c7c1d383a3071a16a42dd869f10aa0d3444a88f5121e3a1a44ac91f10da231444a8979125603642aa82a523e121562dd85a907461a7c42a48f591ea221a42ac3a710aa0e8c484892511e6243c481492590fe067c42949038356240a487c867033e2262484c1ab123e23144708903836a37d242ac88111fa067c42a4901832203642aa868d11460fe440588da91f706b40d58edd1db6083c77048f9835a06ac49248f5833e2162479c3a3124123ae440890310ca23bc2aa82a50d1a47c2474c0931d1523460c8819f118a202c34688c0919f3cd47b682471d491f961f487e5035a06ac10b86691e6a3d3c1038f6c8fcb0fa42d481ad035e16ec46988e30d3e1a347a88f711f66197c1448fb704ea2342090c33f064e214c46a87e502420c52343c1ad03561a1a44cc68d1131232e0d781b1074a4e1c9c0838a918b247c3468978907b20f43468822911f06b40d58227111d1f7678f87dd112922e61038e0a911722e40d1819f111522e644a819d1275052645c8149029636ea45cce2d028e370a454c3a5001606bc0d58019197e4e1a450c3b1011d226e2ac92008fcb06b40d887e4912716c4009909491230ef4463488f842e234a441cdbf1b7a109c6e0487d82ce1b541da904490f32484437c68d130d21ae476868d1205219e42c868d10e12196476885501b22202431c5710aee318a42fc36d06250bf615282fc908f071411248418bfe44da41ac9c90912271a419c4f51c6d20b614691fb0c6520ae00083871196099432f85c4904b003c002808c90330f249dc481582160c9c35183c120491f5600780050fa9203e20891e8901715ec37947e7879e3b52315c23d0c551f8e1e780a7030d1f661e787928faf0a5485547d58af6108405181888f5b0e9c2ae91bd0f5a402a3e3d019253617aa3d6d3c30f1e33223cac57b0f711e4e2bd8ed5001a062a178c68d0672471212dc25b04c20e2a176c2f105da3d22177cf0505de3c023c7c05b005e00323c6d0190e8f0db40be473f846a2adc82c473d809a425a379c559092a1662363c113023a0ab2362c6230d83017c220400d801a406a14dc00d05351aee00691108d6700344f44697801a2a7231dc00d25c9108600684208c67003487645ef801a42422f5c00d18f5171600685c48b87003463945c1801a492a2dec00d1a4913ae00692aa81e7003407944e7801a18ea232c00d0c65105e006908085c30034921426d801a09b216ec00d22ad0afe00690ca83cf003434b41a9801a16f2010c00d0041034684a80478b56110201ec03d1d9e11ec7ee403d88f211f476340278dde214456f40259972009401e804701a2009c4948b69083e2da41be838306260b740d484b503ce362421a8d7483cf079c21a8a0083cf12d44da41a996d20df41c1831305ba3562068ccb9004a00f4023910b06ea0df401387e316d1009e01e8611004a00041178026816b45cc18b81fa808f00f40128c910d8e328201ecca5004a32e400086d9070e1b5c1ba86d5007a0cd43348267016a011c64640b5801a28d49204047808e00046488c810b860afc6584047800232441098c80807b003400086d90dae0dd41c182e126fa034401e93170b7a18042fe861903ce326201ec5b1273100960128047194900960d48cb9008e0094646803d016a0e1c1be828900a600041ba8c85045232b413a866d04ce170c5ac43f587ea295c55e41a9997200940d48c8d007a014c64c8667082e164433686b307a6321465685c30e7d105e2188ca08353323401e8053008e13aa01ecc8d08ca442c65a81a90002320429c837d278a1e4c18587ff195a139c6388417007a0b4c64a441780020e1c1ba82670b862ea20d4cc99082e10c40d4454380023412275c00120a100960128c8c88db08541038d26804b11b42758047004a150c6528b691751150e00085c305a61702012c46d008e32e42a180250b8700046408249195100962a18025236e19ca012cca5000213ac6408215221631d4000838706fa08a414380251909150e27580010db21b5c36a85db05a6193432f937f045232941c3837d0512321410780010a861706640824718e1150e5ac8275195913ae000838706ea099416988ca88db011c652846d193900f601e8cac88db32e42368c95086a00f432f8cac807b000464082150b8600f488b446d992a011c35d85310a8611b4000838706ea099c2e086c10bd617bc27586c5088a2e9c1248d1908ca33fa362cd8908ca3482275c435279a35742758d888b8300041c3837504ce011c68885c11afd1b06360843519391b060008c810b8e00b412487c68d7700046c08d151b22173c10a84350d7617ac2f78e7f08ca34a235dd047007b1f5c3c6803c808f003465c86d90dae14e41be8047035a180483585bd0baa19bc9e286bb1ae6442c6b046bb993a109c8858c98808f32e402386630bfe14c429f86c10d76446488184c08d77) (ReplayFast.packedGroup 6 0xf4c44e886b0fba21240d0888691d315ec471c55b093243ca470cdf31ce2082c70448df836a0b2246dc3ad0a7523064bc819b1181235e1cf925b0c6a47d246ac16707624112450c55d0016006480588a10e2117360058013003a006424985cc85df0eb417748d38672207a0e3c1c71a55188633b86210cf117862f0818a8bf317e41248cbc88a318d422848d180be116c84f48cd8a9a1a343f7878891970ed48f247478312061c2958746917300240028136915701bc17080f32611224e0b582e127650fee8bd847083cb0fec4498a9503ca2bf2449c191032e2aba247c48f1d39223e623921e84b7000412d43f98aa60fe2444c435256d22162ab9250905701345cf46c588be1b12406d29b2189170e0e685c28e1f1b444cc46b5a01a483a165c001059511b618f8f3287af0d5c8ca43d5878a26ba113c2b1022643920d8c1b1120a0f541d283b1042e089c413880d10d6068441c43d587aa06bc0d5826500fe210a1ead3870c9606bc0d58265001600640468271042e089e17682270fb909c6005801d122647ac1e3882b1111085e442890d034221ac48841b1835606bc482884308d611b40d885a9035a16ec35a884910fe1c3c44e83d507ae0a5c0b081a1042e25e451a86d106ae0d44490869f118a24ac81e8f63054a09c43fd470f8e1e241243fc3b3111d216e041919e8d6b06ac0d78905108611ac23681b10932166c35a851d10991ad6482846d1086126435a446d88da210a387c1b1128d11b60d581af08d606c438783b308d91c3e0d581af08d606c4447846d8dee089e4358946842f235c43f81a111c106c60d681af03560e949c3862d0006192c421846b11261bd433481b10792226442d846d0452237c46d848911c106c60d681af036206ac012838b07ba089c10b870e912706ac0d7884308d64c7c4558205112522ae44985b10b52187410a485b835a22641f3865f0cda360c13a8d2084e7216c76c82731ec10bbe1ab82ee88d70ec4235488ba58605ec1af4215835a23e410a8f4b04163e5a10ac207042a3d7242ec1a113012126424888b10b921364a3884d1139228e6f382071bf9226646581209127231c44e88e70322476443a488f8c924e1a444c3c71195221e0d883b9077624ac3cc891085b70b6c1af48818776244a43dc661051521e6700820b1c991f969c386690fc921c60d681ab2571053e28d8579202e053c4499210909b06740c9884c90df125444d42ef836206ac177486b913a064c0ce8875118e210c433c5570a3a219a15ec57b001606bc00e8019057a4354433866710d320b4816486789324352424c88b1092068443648558a1e1a8c364477391fa0a5448846878cd208a2176c1ad035e0f3c44a424d849a3e620bfc56902fd04863b9868702420f1c1e283c906da16c4009801d0b7606c40d586ad120a231c489885505da04c41aa82ef81ea0b7a176c1ad05da0d4c1aa88e705de21d242ac29311ce0d4c51a42ef83ba040c78042ed90aa0bb41778f0285db0bdc1768f4490ab3dcc1768f048ee704841e2892c8d0f04841e383c50b5216ec0d5885510ce1b6c343869f0ee623bc48b890b11aa0a4c0da8f2c8ee71a1c09083c712422414489886911cd1a1e09083c5125a21ac0b188670da2215409083c7076e2484482891307360a9411983270ef61dcc42188070ece1a1c66b82c710ea259c06c9263113921ae09083c9118d219e09083c9118e04841e383c51242261c482892d1226219c434868711cd21a60d681ab052607740da8f1c90cf210c43a819903222604013889c90cb06d41498f2e90b7193c200827704ea3aea42cc233215d215643c81210d120db437885610dd1214e253846690471a344904121804a04823f2c1ad035611b46a08d0504163472236c1ad0356014c2368d108243048443e800b0032004c0d781b107520e2c03583eb01251c3e43f88a3032a2382371c2050fc90936371824d04963cb2371ce9704923a82090c1210dc6208c1f483a707461c3c42985a9035a16ec0d5869f102e23347cf82491e81214e0d588528e1f16a4005801d0b7606ac34390c90d3e1c3c429c86b1c4a09246fc470f83563e7c7a0870f1de1208e37183e68e1f092443246e3835e06c4371838b0dc60f840d581ad1476059c0b485a90b76208c38788a310fe23341aa81950d3e1bd448448238dc60f840b381690016004c00e8687069a432409890a110e91b8e1ef86e3035606b4408c217146a1f962d885a90c391b8e1ef8a3511cd0486001904507461b8c1ef8a350fca28d440888230b6206b42dd81b1024120460d681ab1022085a411c1ad0356223c46988118cd242b2371c3a30dc6248443785a90b761a7c34381ad0356204446688179bea22e471048118b5216ec34f86871206239a371c3e9074e0e8c2db85a90b76215434f86e3110e20344408899120621fc1a688111016193473e481191122124009801d026221ec0818ddc8dc70e8c42a801d074e002c07f83e9063e0e340d680130356205c114834d1046214c475881110e2219c42d85550dc61fec3b491d7026e21a49e18815109920460d681af002600640c88859256219ac32e8559051222ec05b80c31021216606c85a90b761a7c00580191dda3ba441e88d1048e23a2429c5a90b761a7c00e800b01fe004c42c819111564f0c80b81369047007400580ff0b6e))) (q (q (ReplayFast.packedGroup 6 0x25a42499101032e2324422857b0a76215c1b6818d01f206ac0c5484390ae0204949483d802625a241cc09f035e215a416c55909261652410c41d212e1684002840c8027208400986ef104f208c2cd40138026209c464898910ee208c368855122021f444ba4013904e208422183d312ae208c880801312e913ee9e584fa904f15ec410805110471264422472387621c8c039900b010a13aa410c8451042227c28e8877032e23246688923068a009c53a91dd1312241c48a85510d1a0a541dd881e904314740ce88768d2f1a5c8d5481ba072496a408c6970f6213723f2d25b0c6a200c3d084548fab1f5446447dd8dea4c723ecc57b0aba16623eac465113d1f460b183f307e215d428787750f621eb23e4c89f12d21f1e5d588448f5b0fcc1f7810509b91e4e2be92108f1f096416546e3a5da1a6c85146c7846a0dbc1588267208600c401046bb8ac606bc26446ad8f92106234bc3f107e61dd2343c3b100fe410a31dc32d06660c9c5314633866a4434032448f9d5e123a2f5c0df066917362bd82ed0315170e1e5834d2429170608c92a302ae027c05180f2819b059c06685468b7b0ed463f45bb804203fc03993568b6f0ec40be45b1814e0a2a005c00b115516a600588928b4f002c3c7454380161f52277c00b0d8d13ae00587d889cf002c3c9447f80161f1a232c00b0f59108600584ee882f002c2d34335801611fa156c00b05590036005800c8537002c14d42f580161aea177c00b0d2d0bb6005863a85c3002c21042db801618ca15ec00b0bd50a8600585c284db002c2e0424d801616f210bc00b09d503ce00580f2842b002c27341e7801611920d7c00b082d06b600582e08357002c13641a98016079a0a0c00b0351008600580208243464412382a08027004c62884111416142c26680c30e7a392a009c50b00262d2c2438e588027142c2ab8141077a04840098c65141e29d4814855117622fdc92d86350d1a0ce41788801198a1a8c3818295053230543678bd5171a18449594121899a04820a0c4cd167230bc6198121890e10447e991bb0e7a0502009cb4b15d6064c619400b835a002c0d58811001608142d885a90c3a002c0d581ad002606bc9604013928e004c0058121074a1f9400983dd1131084e0bb817906da14ac0c541b182e23a620d7c00b053206c200ec20d0426378a009c00b0dc60852005c8e700260bd4421801d0015053e2a685110ade122c4f5400b8016160416d88e70026085c00cc6f71c49002e17a88e70026085c00c800b107206bc0d5846b05da0cd2005c2f511ce004c005801d842e0bb40d88947052a244a005c2f511ce004c005857b02ce173424988a1003a17ec01284aa803b06b40d593708017239c00982f50aba454c00582bd06da402c0aa8a348017239c00982170aba0bd42bd8599036209040d6800b035e00740d5814f0cc60894668835f079a20b44108946829f053c473401985b60bd4473801305de150c00c8a350026239c10b82f502ce00943e89044803316dc47382f50af6002c0d7801d00320db4126887110d109362d482db0b76239c00982f5075a1a7c1d885b70af615740d681ab0b321a1c0ba82290cd2206c41e824c8d0f16a42dd83ad0d3e157438888a10d0e14f499746878aba15ec2cc915306ea059c0d681ab0a8e129c34392d08b6f239c00982f50af615742db85b10b5206b400581ab05da12648a985990fba0db40c5865b0452031433484bb0102103435647dd91ce004c0d58167035a208c3ee82249047009482247dd91ce004c10b82f50a861f461e6877399a20d7a356c8731c3e385470b847912b5150e2ae82bd06da05ea15ec57b035a06ac15e918104490bbe10b85a90b76150c17786f70d3e23147cf4543842e24ec43683450b5216ec2a1851f19a24a9c34f88c506be3dc22a1c86d12a2145437b8f9485b70bd44738013042e06b40d5887d076a0f3416d888b04490b6e473801305ea21f41e681ad03560b6c11443358ee624ea16dd259177a085c0d681ab0cd232cc16d822485eb16a447380130a860bd492c85bb05de1a7c10b83351d0e208c460893e866b239c00982f50b5249642dd82ef0669150e4738a3511ce004c10b85a90b760bd492c83570dee0cd634f855d0b52147494680ef098a131c29a87d10b290bd610b894710ea065c46342178b52048443f85bb042e0d4c34f81af035611ac12081b105ea20f47cf42f58b5216ec34f81af0356048423583dd11aa20f46a5421782420e949c381ad03564af2009c217002621fc3564013842e004c41388a9024109c62bd8c970a3a19bc028414f835a06ac1144013842e239c0d685bb03560bd400988ad0fba213442e822504520d5c493831f066a126448c80c3054a025c914814f1271004e4738121074a09c413781ab035e099c17a81ad00260064114866b11b10bd647381ad03560bd409083c911324c7c3438acc85eb251c10bc2f511ce0f4c4218543113a21ac0d087dd109225e41768a3506ae155410b88c5063e207c14a81b08a87150c44e485d91ce06b40d588808a87064c463884311d2217217ac2f50242150a440d25510991ab609089468a87251c448888105da210a17ac8e7110e251c43f8241076e16c42d481ad001600742dd889920260e941f0834d21921a7c0d886ad19e6352c2a18d1d1a9e0b0417a8916910f) (ReplayFast.packedGroup 6 0x62c0548217010a4d1c0bb40b190fa22442be83c90316049435c8cab01620b343ed40b187924a6c1d880b10f5e001c2dd93c6859b15f41e4818b024a4a6c0b4926f057e1ebc83393c70a620b32448c3ed11172814443c1a313410fb61f6887d90fa2206502887f834226e243eccab10ef26e443ac19f134121ce948830111951bf614881f70bdd160e2c1828685771d341c783bb04660aec99f41b9810a00820dbc1b703721bf2438c3cb24d9178608880df0bc121b641290cc90d71474028486986da1eba3dbc3b126a51a2e34591248dfb1bf43db47db879246d23bcc6d71d991c8e2ae87228d171f6c3bc401380261a2a06bc01301ad18c600986308ef3004c3bc47b780261eda2cfc0130b3d1bee00986fa8dfb004c37e48618762207242ec3c7074a08d488f915090a30eb440e463d85b60b92150c3ab0542070c31e8d2a909f15bc544484da0d21ef486e807505da1ec2424c51f271d0d4e1a98d36908b144c41fc33f119920f62b78c5e90771a34469483986de4b2a417cbed03f6013c8ae481d8aba46f4805802f0f930f342e6805b1da91df63be8cfc8f8f09b4363479d878a0d348da47778ad22292382c62907d11a5e2ac84931175160e067804f026d0fce37a82d887e30cd49a8401380261c140d089490f3a004c382819f0a9e05841e483f110ee4a7c4ba85830a0e0fcc357892f0d461a5c3788da687e71c14009819f10ee0fc41d486f11b990fc63ce83c90eee0e8c3ce80130e0a067c2a7816107e60fc44c4887712461b4494f903d0b0648f23bbc79d0792004c382819f0a9e05841f983f1131221dc368929f12ea160c28387770d2e2014351903d204224bc491868923fd1e760098705032a23222c1c7c70e0906ae24b92328027004c0d58982889f0f242be88390d71063e2be8217031d06ae0d5889e889b01d4043802087db05ec1b6929e83570fb40d5844d24b226221f6c1ab07da1136289851110c10fb60d587c90b0a160c2a686d107da0fcc1f8844d0a521e74227444d8b0a11340b1881c889f113c033928c8f8f15b43e3481da10605ec946881d105e229a418c17b251a20be1b7836d00f201b441147c590ae02042b391d101be1f12109c213254203ac06f87b4905315f424f856302ce062480c878d042e0df489c444d8c6a11323f5c3b12415084e08d929f2542084c1bb836d0146402c57c83348fab15f43da818910521e320d5c013130606ac44f87d513121fac44f8831105d20e62d3818a9063330c43b81990f662322417c7eb113e25240cd81a3108a0ed4417817b109d20be830806d255a2ef42be821710ee062405185ea905301b410b47eb835625d23eac7d512e91f962b787ea8fab1c143ea88c90a9a2114953892f0afa250c48a83bf0f662524196936d19a2241c49182950d1a207a3eac19b0332252466188768f8f15bc4b647b38afa11fa252d25b052a40aa22ac4a5024a03948ad41ab913e06ac3e3845524b220fc3d980ef0fca15b441787d507da0fc42c386eb0f8220743cf83b12512113a3f2c01310751f56244883088ab1f1c0d5801319864964841817b251a0dbc1b6807900da208c22a87b312c6152c4bd47b3802615342a8895e88ab019c00983ed07e60fc43d9897b12be22f447f86d102c615d431a85290f3a11523d9c06707e60fc42b687e502c61ecc368819b0a521e743ea48278226047419a47e58fca230a411d13f0f6a204e17081868e8f1ed43a347e580ce01fc4b4890707da0fc43f247d587da0fc4478882712691f1e3e381aa8f8b05f41b687b5030e1e3408b87d505c11ed6051809f00411ece0cd89408f630f3c16d8186835706ac43b44dd87de0f342b181872032048c29b83350c6620421f7c0a3253906ae44f81ab0e0a0fbc0d1894887df0e9c86b81050ada0fb41f887b124c60fbc45985630a96419c03387b509ba161a1f7c10107de45723d8c101020a0fbc8ae881289bb1f1422743ef853601341f683ef1c6e12dc72541ab8e0a227c0cc83ef07e615b426e87b30f861ec43fe879f0346208c4a481ab24c621120d5c96920c2019c5de83b50ad20fbc1f9856d09ba1ec43cf83ed07e2152c22a862d0dda436425c8d691ace06aa411c3ed07e2208c46188af1026158c2a6926326da419c45988a700ce209e31a8454904715b44118941105233442a6936d1236161c478839b090a496c37089350c5a14ec04087d106da45a480c48238ada209c4118586904f152c2a688269047158c83383a721ba121442283351033028c0614811835e44a23eac5370c651f46051883888ff0e9c1e4847e8f6b004c45e8489116d0bfe0ee82fe8e0b260c009c01312921c1444f88230f5a147443b87b5131220640c888c88f6b155c41187ad0a3a21dc40889750da215543e888bb11911eb637a859a8d2f0fcc1f786968e0b20f437a8cc3074e15740b783ef07e221242cb859b0faa21dc4ab856b090a14343d689710f6a1c14241809923d62452424ccd1198615748af816f10220fb41f784b910a212dc3ea887712462624082868d1e1246ec7df483d92ea204628b8810904f258c931883e85ef124c2cc410f85ee043a21ec43d028111361f683f10aa2113492d481190221bd441348119292004e41e85590026227c2498193033a232443b851d21a906ae1f983ef1021004e0d5816f00261f220d5c8770026)) (q (ReplayFast.packedGroup 6 0x1fc2ee446b846a11aa3fcc3cb02ce0ec411a807f208617743bc826d049a45ba343c1a30d0e1fe2498c23d051124be07c80e781ce24b605080a500411f1e00087c6922b0f2c14592a903ea06ba20cc419067643da47cc23512291a1e07e891925ee066447c821d846a24a448a83c7236a41e41d38687043a197c00d492b874e4eec86e8334925301fc4814927878e46d483c83a719a24eec86e833524ae029468089258cce0a2a491c2210ced246e8e78788922f144c3f2477d80d210ec244812b8d1a2b8207ec0fd02562a1c0cf819915ce1ecc5a240fd81fa04ac3be87b314be066407e8b1c8efb297c3bdc19f1585082e50e8195146503f609580fd2622082a314c19f1371082e9bd8629025603f437883e904162482314d37b025603f437883e91232082e31481f281fb04ac10587b3122e082c07e812b0efa29645498a4314e608cc92d839f0da2058c1e188070ef60a946688a6c8efb1e748e38a591526293c3be8a6c922f04ac10587b3033203f447ccb1511f22d5c3f28b4a915b158c668915f164e035490c4835915a4e6c4e789bd106a1baa3d7c7af15fe2c843bec233052606d446b420b81fa082c5458a59152628b4173d25b0c6a01a43be420b833e144c096caf515d61f9455f40fd8256021407e936d263e248448d891881fb246c07e41218cda031207ec923122e021409583a507a624840b483c90afa4a6c0c586b907c204943da81ad0d3a0d8409681cb01fa0994134837f070e1f54334866d05ce438c256847d0416292c0904923922e4a9c490ca43123f0654516491d8a22161a48bc08526da245a48dd36d0109245e0958917033e02141d2891902d20f242be929b03161ae41f081250f6a06b4289869d06c204b40e580fd04ca09a41bf83870faa19a417390e31bde2aca090c1211bd924660cc819f1551245e0cc819f254e2aa2310c6210cf124561d3807f08d64d9c9e346418466477a0f9d25d0c821ddc0bf8cb30c7206a41d39079078a0fa483090dd06c20cd430c81f3045118863b186208f5f1ebc5864913942a496c4f347af8332294a34ec1c50f5e0312090cead1f0e04847e241cf8d3a03f40e742bf937201a44f34065857e0192455c00511550fc600483f08dc70ebc3714873806221ca356c3d30d5917361e685cc922308d43cd4903a2a208d41e393b3074a240a387c3390e1d21565668dac81bb0ccc42a402980520372210c3ab0841243e1078094921b0ecc32486ec92170eec1de8b1c91f701ec062412b91f6314447d812b0916310247dc12b091a1224622447d89122a2a147c28f1852122c60f428f891a0a3a13ec27d08fa09ea3ebc56f16951f5611b8239088106e61c887d6825704ac0cd81a3148604ac0d1890b0b024a9c3ea88fb037218ec1af86f71f56085e2be849f042e346c05180b9102123ee0428993132a26444cd899f065a12923eac581134223ec3ea490b825623ae0d18829834228b2252c3950949085e2b1857d105201e43c641b98afa11540dc807900da1ed410b8188837315f422a890d0e8e085c3da81b8913329f43fcc199167104ae0958a7d0332067c5028b390b0223ec56e412b94fa28144858c2f0332067c09587f9166e2cc4289856f0dd64db4584412b95ee30cc4758add187a15bc2c386eb0f822e943fe8cd300fe2264297845524de1d1c3da812a921b0eb407b8176921729f45028199033e2ce456e87d58afa1b5492e856920c24ab436280cd0fa923ee37b8569076a4ab486e87d4837340641bc81b90f1905fe0ec8035006205fa3e3c2350f8d231e4f789d10132283a106c8c7041904b65f6812c8417082c6f6412d825a4afc47d46a98d524caa200c791191e099a10ecbbf046a08740f58ced1a5601cc15a826c84e709cc20049098c360502105cf551e8e082c7c4490586b208b23e3c1f50f8e0c6c1c5459d8b3a185c1818904920f08d41d2859d0c2e197c10e8266915700240e288aa920b0f1c11a83a50716197c56647c7856607dc3e3490385960992274c52b09d1240699181d691ff0dfc06982be91fb169482b48fb825a47f40c748178d1a205a304c609225523e62898a4291eb198c1164417857e105a479d30d04d50836715820d1c2d14fe2a0853e819705ac06548f18a9a152c54246218cee188432d420d841a380a2eec26b0bba0992342c025071514fe29f868507150196010807300c923be82d933891db10dc71c48eb8a2629f2473c52d1a8d236614b89ee8e830eac3a048d58ade10ec244848291a7283c464c48b141113ee08d857d09f643fa448c89100ee0082463c66f043123169b9899691870d149b748b78762402a313c6271167018c220463b916e18ec45948b78c7622da460c12f024e008245ec1c3201d22de1a2833914c122ce537833f17bd22be1998b78915b144c4c748ab856e16b410048a98762059c1c59161046a196a453c56f141d227e44f8d12914314b48c6489f950243f2448c8910041227672d88891c7104ae0958217057e019244ccbeb24f230f2449d17b231e1302448c2bf21f51ebe3368268837314bc032411f823e1eba039c073037102c62be83cf2032062c09282da810b02140ca80b1137121f61988b048fb7047c90b4085810a27423d7c11500410b364df8199132502c6042937b19860214502819b13a102162be887d076202c41e782352032) (ReplayFast.packedGroup 6 0x9ec0b986510ca6077c0098613043524f61a885c08b3f1ac42cf86b10f4f2bcc6058bfc8b3f2ed457982b90ad20ed4805906100ce21cc2f5928f04660a541c7833903721e043a6824f036a2e4a06bc34b0f4d004e06b859f00260aa416247478a320562032c07f0f6a1d1c08b806492770ec43db807f02ee02ec06f892c904f209c0ab431385ae0c4a46bc7e3014e22b60888117108f06b405d473983d231dc48883510e711e9e15592ea8edb064c5794739814a028442380208b7b0ecc2de40e181c203c40104731974601a456d472b86862dd2358c1a51341188650b810b143d06963148a91034a181e37a91d6834b2a4424c8629034a0bfe2ab88ba834b2a4431482ff034a2a1a17fc6f507d20c7c3ee9213151e290c5458a5f078a0264539810b0d4648a49b582a50e5629b43b6889705fe293a0d2ca910c52235c37a81a507e647ac5498a8b14b228b41d1843b00d229b434688ac834b2a4431481a51486235c54986f5093215442ab859904a22a3c5458a5914be28b42b58487082210ec31a806901321e9c22941a5952218a446b86f507d20c7c904849907a605bc8f0860720f206945478a8b14b2297c31083c50e6202648d984b7026a1abc53986b12452042c35182a51e0a3c2c77f82930b9e1ce246bc6f507d20c7c97b8b2d2772297c52c8a8f14862a2c1e28099026a1abc539922902161a8c1528f0514da0a4c44b8a4e915b2b8424382508f4f1e9c241462994fa18a44d047b9893e145c2ab857b0f721f9c05480b1035e461c408464f91ca0942314ca87152218a449e8b2d152615ec24c80510a06155c2cc91010c9d1d460d680c48c9f29d424c8a8f15162a0c24384110ea21abc539864f065a1a8c3468fd71f5229b4875841d06c6186483a475195062a3c545841123ba297c2bd8499079a0fbc0c5909702463df40d68297115a293a327ca8f14e625f45164629952218a48ee8a5f0c52193c4748a9314b218d492d88030ea24a1c0348a2c907f18d44a0925a8c9f477452f88e919a20af431d8a59094a2a4a314c93b0c522a2c52f8a59004e2a4c92d84990c9e4404547464f8ff61e942a88a43077a15dc6688a6d0e1e20ec5398299149e094421d84870822120432784828c53157452c8233052a009c54988d7127e12940d98a6d063e0cb4314883f184229ca4a0cd63100524fe2a883bb107524f653a893b945a064c52149358e1206e2499c3390371249619e9260890315cc21d848709011c3e1de8163054a1c3a0f5c0a51a0207ac49249278cce030a48cc6f5263d245e1a68f20919b155c26248cb938a19da456c49901821a7404f85cc90f70dc411d907c8dab1b5420e483f875a350c0728833866a05f23d7c3b30dda4bb498146d58e7a1b52372c83327091b56302910b051518a61a18a4e8c0f119452145098d4623320f9c6f103e5137602e84dd0346066461793111689137626e805d18b614246688bf28a1303f402e8c550a12137441f81990d462d1450582bd1821137602e819f15cd0af61f784dd013e0af440881af06de01e419a82ed246116f613393070dd911fe2b0862d0dca48ac1fe84c881bb08ec499405d8346037402e8a0487cb19b4976405d81ba0f944f380fd0c522844284856d0332017450a93830dd50f9607e86291422152c3bb8a1507ca33444f943e58a1215b43c488050f464e0c2c3405da0c215a41d3907d00ba4e2c97885bd177a1b5407e8a1102ce1bc465984b908fe0f248ae83e507160c14806447f8de2142409983d51e2a041c4e0412d814e137206ec0fd025a11fc61b860718661424952854b0912161c3e087c30f3e1c0c3d78c0310f641840338cfd0c5a232c34480dc90f730f43f2936d17491ebe9b68ba50fca248461e404f809e16c443d866724b9181e0cc812d167111fe096819f15b904b609680fd124e11fa260c3a7218e47ac05389430fc614ac49e915f12763afa23fc1990c0e1ebc4568cd1079246d42c0836126da4cec23f8563125614d400280a322ba030c027866f0452147c6579291098122b61f7892a8f5f06642a587af0d5e04d459581070d460ccc78d86f1115a2d5a3d7c5090ada06641e289af16ae4db48e3854b0f5e161c37587c10ffa24d23d7d36d0f3a471c24487af1631181e5a8931126da245a289c0a70c0e1f8a096c199033e03f449f92f70a26142448c82010259144e5528aef0402144c57487e5157524fe0cf854b127e15b4284891926220f24561812d15d62bd41d2848907c2161c18f87bf0f821da43fe92791596471c8098ad11566041c35182fe927f067c578493d87de048c19a80ba9277013c498c92501852486830806d177a0fbc0d749179766317c48b8c6a920f1a8c595485d820e0414595483da0be0932100c7e3128614e405383cf02d24c7c8a8861720fe2174483804f0cb20802343c56d107903f63438a8701fa1a1c490801f14152486343819916891a1e343892113411a1e343857d124218a423f888a8393072411748df8c4e24c4220433f867e0e5c46f49398ade30ca490c6870afa250c07e468792421a1c521492192424dea073c0f901ce2452490c19b0d0e29f407e8687124e248241ac65925cd08ae0f4822a8c9f025c3278b7a8d0f1a1c04280fd0332270c97b8834926b2c4c3c48b0692670f2c85f41ed83ee07b41b041f983f20a2a2eec3b1046a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac32584e884fb08cc14a83bb065207740dc877f0f0a1d543d1827d0b0d255e24b80c2823740a493d807900da0622078c2ef01e2046c0ac495589ba297a43fc87f13e5254e26e89a092a3141c508487f99a221fa345c61f0d150fee24b80830c960fec42d42c7a1ea00bc05d42c5858a0b1c0d980d5045e057c30885030d9d253e06180bb092e024a4a6c3c723b249fc06180bb06e2199c562494b83d2476493f837106b20f1c47a8288929302844938792928f1554368839700d2095492d87fb100a1dc43839270927f125c04080c092030f0c9104245854a0e5c3c082450eca4ca2413d28d01de209a47fc49711db0204062487389de1e5c15642558c6a01a412a925a90bf0e9c9ae41b183623b9a122c6d10efe1e043b887fd0489212e24b9364906b1a747928611237e0862239d0f908e51fb608590f126d510f60899320880f11c4761840708791e0e7288e7308563902347c68f27511c2e1b791668e0b0dbc069413b8012001409d468f8d1e23b472d468f886610e471e463980923b0414f46099cb639642188e48806f00dc20645e396221a3c5924415800e1052129c07b1b5d004e09e87f08017094c009800b027a30242f145bd8faa151a129cc3b0016094c30444e984d209ac0e58379046e0b840c581870a6a028c07088fe834b0a943c1404f823a044c0d6400b8016004c4588c3a8017004c0d58013009e0f4c0d28c5911ae002c2de42efa54246243da418985c214b4295818b03120ddc05187b505de034a027c59f009d094e6048012809f094c009c04f00260f5632392ec83bf1bc44254013809e004c378870510961ac4988935e802730ec009819d009e33445794059a54604641f7834b00b1013e5da8bfd0ac2013c0ef93110de20ea41f491eb22d64764933831f072e306c5aa8bdb17264b141528233036a0a4c681870a83bf013c0ef83d50c7109fe28c849f04fd0f5624b86470186031404f80a300fa03cc1ea82e1227e05640ab836f06ee460496f84b509d10f562b083d48f5f4e8c04980f3230d1e4e05092a883bf1e4c0ef47a786de217a3cbc2b101c648c23c9c59f1875077e0ef804e8f071be43b5887c8eaf08cc3b847538b3e2bca31cc13d002518a60ee82931e91004e61d801318b1013e02781f30bc74c449b0404f9876013c3c143d58c8e125c21f417f852a2f6a027cbb5177a4184036875302fe029c3f180c3009e06ba0bfc3d502fe0ed429d862906be44742f18bfd0eae1e5c5c945e38bc60f54659925d0c721e4a2f1c3d50ea64ab41da90dd0f6a030c33785e28ea70ed429d86290ea630ea3c9c1a90c32178a3abcbc517020a4c9de43d587aa1d5a371c4970dc51d5e61d87570f0718245484757876a24843ab476d85320a545b8475d83d2029c2d883ef0fc61e6c091823b004202ec061803125711d5e29d86290ea7065c5aa443f855a10fa371c3cd07de061c37180c08e9f43e405d474b96ea0a945be4749949a2c040c88ab08e57142c8f146e382460ab234ecf6b23863c92347c1b5160115de08b811108eb0ab405d4473995e49d423a443f88e211cc204843f004115d62ba857718b9194619c872a8c13067457945e386be05fc11745698eba0c720bfc3b50ad249940bf45bda14a2ff213fc4fb2541002e0098a210572002c98986b1002630243b6827f15e50d76480867284ff0584831838f0c922d5460d8bdb054a15841ae87af172608c41bc82970ca24a7c13f435d8c920ecc2b0890d18c60d74033807b00de0b842de85190f26182488445bd8ac224343448c1b054a154c0b0838f0c9231a497c85bd0bc61c743f681730d92035497145e38f4a1da417d82750902312a2dec2a5071e42ac13f877f0f021dc43b282310b790d76135869d06fe0de411b882280171ac400982530326002a0ffc1ff0639002e1c782b9076619245ed8b5507760fbc3e6811925460f3419c85350a56025c04f890d0d1224f45c99303052e08c41bf90ab0efe1e0c3aa870304f6076c18e800b01e644fc3508269213a1b2428184c284a730245794013976a1ac4009825306ba1e9c3478bfd18360cb460d80690e922d545c985e30fc60f3c28982990d5e4be408b837f04763a8c07086e28e93306c1ab87488d1f1ac40c987a686bb2ed40ef82b926261d2c1ae874f18362d545c985e305321a3a3a7c1810b3d1d2e0ef82b926261d2c0c98c1b16aa178c3f180a718c631a497c86af022e054c41a8425101e312a3a5c19318361d265aa85e30fc6029c6318c6925f21abc08b8835084a3e9c2088c4a84a71ac4009825307ee167e0c98b5484a72ed45798569076a402c8308c0b10e617ac05281f5251e030c1458b930cca0a64960401397b61ac4009859f04a51d1e1ab8f7284a72ff45da8c0b15e601a41298c1a8ca3077437c87570ed609ec582809725424be2129c32d04660a541c881b90f021d34129862d25d9167e5da80130d62077c60d83210d620eec119829503262d540348553071e167c0dc461381e605622cfcc1b054a05843bf87810ee21c7c0b980d504fe046c3a3427fa5f21abc6a6421b836a2df20efd25915e5004e358859f00262ff41a5819316aa0fbc08c92a300b3027c070815680272ed40c98b5518c610ec951809712fe01a411982950726154c1dd8339127a2e4c0da824f0e961d3c3a9875500b21d243b3870704fe) (ReplayFast.packedGroup 6 0xe2c11d87af01750ebe15c81df00ca0dec1e7929f0d0e029c08d813b018612141d786e50dda068457a86eb15cd1bb661e86eb185d1b965d281a1157d0ebe15c81df00ca0dec05380c3128614ac1d741df99a2077a274c48d09162cfa0efc1df027611fe23f8b3886f73344440813b857204ec02e837b09d2007c260813b05720174274837b003e471c3f180a711721a66806894e89d3334409d887686f704ec0ef869906f6498c26e8a4286f704ec0ef93ae82770e8c15c835509d2330c1d183550d3245ac824837b06ee49dc09d469983be2742274d0c700c90a8e80a875505461dc2258c7ef2749077e66881de89530ab406241df89d233440cc8195145a0e8c0ef8195030216041aa8699137241248b5837706f604ee1be82b904f613342c080f505c6055c09d901f096212a42bf91310a8e02ec02f894e8d330d5434c83e883bf077c0cd81990dca302c53e46e589d2077e15c81df25ee017236ec357055607a463b924d269e0084050823b0f3503761d6835701ba00048ba40dd86ae0eb41558c7701ba49348cc80208d3700cc54046998dba1bda349c04925d118ae2b887d681bb05b406e43af875e1a6c314c6e90cda1bb22dfc0c3018a029415645838a9e152c51244f5a70a1b9427a85be88f7424c89b4211a57638920e6c3cf02d208d40e683ab107a084222acf1109b23f4a0fcc65903f1079e05381e70ded0b961bf858283cf125c1d7864725be1a64349824d0c560a2c339860103cd0b6e7698fe108f63fb20c7c3cf08aa44cc16d82e5031d0176032805d19a2247c02e8a4287cb066c53e405d8332137402e819f0eb606644e8405d834606642c089c301e20174597427b80ca09ec31483e519862d440ca8af087cb28441f287d10332065451447d1947a067c55243e5a4c60f940cc8a8e8c5309ec3bd862904f64de40ca819901fa498c516462984f618a43bdc3550a32407a3bac5a702b918a613d80650c5227423add263155118a607e9263275d09ee13d819b0c511d1e18f81568c5309ec668862884f709ec0328cd108fd18de119829324e518a60ca8adc89d3065424ec19b15b911fe0d08aa887cb137451e42cd83362aa213dc0651671036e5dd80db00ca09ec58e819519862b0a13dc0db00ca09ec0cd81a114ee2a6213dcb17032a334456040db9776019406d8a5f059a13749318199033e2a6206dc06501b625542c080f191b61fc206dc065138502d61a7811922d6036c49e836f0169019603280f104f62eec9668bc687ab1fcc366427b81e209ec5dd895514be236c3bd427b81e227ba13cc5ad260906260cf8aca81e309ec1ea80f100ca06240d58beb19564c7c1d288dd22d620bc3578bfb17ee2fcc5bb8be309121a8c0ee8f571e9219bc85c8f5a83130f54078827919564c441f28b9b17f62fdc5ff818917e50f9613d827907aa32ac1e480f1173611fc1f2834f107245aa1f2cbfb0d5e2f8c35183e488ff125c1e48957018a412c04f807d06de208a1f2cbe316ee20bc31443d7801e0014051894e87ab03c41ea827b04f203c493184e887ab2b2c0cf8a6c817b1f4405e427b81e227ca12dc2b704b509e6078806517d503c603280f10e8e4b3402c8c0304f630dc3578c331272046c56e827905df122c613427998061a8c283854f02c216042c387bf0f821e943cf80f507aa30bc21d82791b0e3fe43ba86f7093a11fc976427998061a8c2c08c270822120446a827905de0f9437b42ef9eca41ec7f4427b98660efc08d8add05de4a7c950837706da025c61383d71706077413d8637174909ee2a78233052609ec3ad87a306511ede2838c2287ab0f5424b86f71ff11d1e0788065259a2812227c6a313f103c603280f1089e33445168cd10e8e13741e4901315662bac24b91c715a220bc0ee81ab157e0a4c7a3848b15c51d1e53e84dd11b62b72227c0f1089d1b263518c148427084c07e444f99a226e2109c56722be113c0be40f181e221d4032819f042629f2194c56f09162472109c3c92026160452791c714e620bc0ee821301fa2a3c35785070d46147c7ac4213892e0f248098a4f238e29cc0ee81ab14b20a4c7a3848b150503c60cf8a8a80cb01940788bba80cb03c443f86c903422fdc2b7874704260ca45658bf317f60194490854b0912141c5cd8be30b0e0cb449a87ca8e8f06843e28aca8d9303c40d18a6c89d313745364329842615bc5658bf317f62ffc032848917361bac2828bee8427084c56540658fd6334c3db80df0a5e0192078c87f01e20684194811b15850ca64aa88db04fb068456140f181e221fa0c4c5070fc903c64ae805902360f4c2c0832903422b9c568854b065a03c457886af0ada141c351827d157e0eac57584890b0e1f0c38186c90d121d1c37b8649121a13a412981888e8f3eec7d08357052e2aca13ec95d00b2046c19481a115a22b9c2a580f115e215b413e8aea81e3046c177929f01e218dc4ad8aeb06ee0db42818abf07ae258a194c95d00b2046c0d083290a9a0f5457a432982362bac1948abf12b6259413ecaf10a0e0a5456886af065a1a8c13e87471565259624b82ef00fa03124b1c27d1565257e244858692bb257426e81a119a228b24aec8db11d5256e2b78aea909f15b442740e9824603a24acc4dd1051062603781888f0b0e4414a92da8c6f0eac177929f00f6072c31b43298106)) (q (ReplayFast.packedGroup 6 0xaee14a82ba8627005c319427d91ae01920f0c07103c209f40ca8b1484fb01c413e8cc3157d074e1f58af480e3074c0ca8070858b123c6f6407184fa01c466189b880e3074c0ca827d19862b8c13e837b06b2074c2b88cc303c211441cb83130a9a1444346814f24f2200440287670e061e8c1628587091a170456783c5248a0dbc0388ae68b83252c567431384fa0dec8ec86f10b8101c624b8957018a01c4277831286f70784128827d06f611442ec814f19862baa2ecc27d0b83330c57a445184fa330c372437b84fa330c0f081df07521bc497b86e708a20dea0e9c1e1167a074c0f081df164e2d5c0a78b4a8b0b2c9c5ab8b030d1a1e24293c615067a473a0e9c27d198607840ef83a90de2158497b83e923b21ba40e9837b163a21945814505867a4832239c16313de11cc4fc45018a023a7c125875e8a033cf42808f9089b70d6406280c302bf1dd40af447387821902162c327054a0b12228cac310ca2aca1bdcb27032a2b2a13ec37b174a0dec239827d0a0a27f426d8a030a4e1614077912900ce11441fe8d1312a115de55c856f8bb21a7a293c37b0a0a136c501847313fa1f944ff450588e609f42b785770a4e0dec0f0850504a21edc4ef45778a4e0dec23981e103be09445f2814f185115be077912900f2227a293c27d06f6496461e44c5891a1312282c56d0ae22cca262c5050dd50dee0cd84c506f5136e92c827c898b09f423981e1033603bc92c912900ce2d5c5a2925b0c6a200c3d08cfd169508ae1a8822a89170db498c447388e628140f0819b13a211ce47f827c88af146482043ed8b7e044e0898796875f2b2c0da8ab286f7078458a42fb8ade257a13ec1e104fa2b740ca8b3884fb066c23f41e183c209f41f68a1084fb0bec13e928d00ce49640f089e71416244c50a88030c6a1e843ad42fb84fa49640f085e100ca15b450a8a0f14121534245856484fb09f40f082fb270509f60f0837b0a9e09f41e4856d03be27cc2b289af14290dee0f089b885f707849da81df04fa0fac2b689f3142a234c2b242bf857e282a13ec1e11101093e7898feb09a63f5a0f3c43b0255078613f824f03c211cc17d81e1849e07840f381df09b601941d7856d0a9a115c262837b04fa30ca22bcc1106f630ba1d7c1a103c2136c032854d1062115c5618abf0dda0eba26dc24f03c2079c0ef83f7098b15b42a68be3182a304413ec4890ac9093e12781e103ce09fc41881df15e209f45d98c550efa317a127c1e1049e11d4032439d846605844a3424f814e07840f381df01861214127839d08ea2e6a1cec56d0a0e1baa127c47517e5078613f81e1049e0e74239cc1906f630da1cec83104fe18f4127c1e1049e0dec9888c1c86f70d3c2e0424f86f607841ce847300ca0e642a7856d03ce300c5d28c2f178e24f42838069046630cc5c18489052606d42c3906f049d11ce1fb8c1d2622300a1cec1a106f715b40f081e71062077c5738acb15a2115c2a583f70a0e0f4c26241e183c209fc1bd8c6b262230da1bdc1e105f70684177c83104fe2bc20f0c37b03c22edc9888ba483c30dec22b81e70aee11cc0348065054a0e742a7816105d61334357856d03c24c445ee8c65077e08cc24483270a0e1a8c2c382ef0f7d0786152856d128a30cc5e383270a0e1a8c244843b077e08cc2c387bf0f821f0c3b487a90ee21e7c3818b0505f6149c36984530d9a078426d84110c6111ce1bd81e708e515de2a7856d0fc6029c08084730aee030c242931118ca141c35185870f7e1ea43958c4c8aef153c2b68c330a0e1a8c24485870f7e1ea43958c2688e7316c9888c2e88af079c4188add0a0e15da1bdc1a107a615b417581e71062077c5738acb0a96141c351837b0a961f8c0808aeb0f76122416ac9fb0edd09f6032801f17f5079e0ef87c503ce019408c827d04fe0b545ec839b0da22bc460c8bb324f2058422b42d583be079c032811904fa09fc343854d08ea30542b2848b181904662af87cd25460fbc08c893d0a6e027c439879708e60084079933284fb09f416a827f18d50b560f3827d17ba01943e284cd0d5e2bd45db8c65183a05842a7839904660a941df83270d46068461e82d505df1da43b8887d1ab60d645ca42d58f7e0ca4626427d8f8a09f4988827f05aa18f461b42d584fe1abc24b931103ce01943e282d515ba30cc5d28c0302c20e6411982a5077e1a8c382877105de361a382c54f0f7e0ca461342d58342079c3e282d48c7b0684578427d83ce4c445e381e70f8a09f22f0d1d10bc2044431e82e08bc30f3c3d8818b01be178429a87048eb7283c67e8a0a8ddb0eec56146e583be2b2a23ac50708e915de5738abf15d61f949888af48a131a8c56844c595ce2afc56e8aeb158612242c387cb0e1224ca1bdc56d15ce2afc5688add15d62b0c190848906f606e223ac3270a11115e1df82a510b10ebe14a883a86f7115c2c342db852a0a5c55542d580ca0e3c9d68abf15a22b0c11982a506420a541ed8c870efd079e3f180a70aed077e09d81e703be222a0f3c1e719a2077c26e813b12b229f2167c82914f9079e15c81df00ba04ec2c080f111b6007c3f180a7092e079c28f8a7f23760b6c4758c3283bf077c1bd82b900ca1f8c0888117014e11d41bd82b903be01944a185390a5614d4053811b079e05a41d7850301ea407c26282cf05aa) (ReplayFast.packedGroup 6 0x4c7c3788a14832b00540ca89d081fb0ca407e805d10ed03f6194819b034603f416a83b506f602240ef89f3076a06641bd82d504262844173844f108903f61d9837b03460e5c07e8a0487670ca453e41a383460b5450788c903460b540cd83290766084c50888a70bda01920ccc19905aa27421dac2d513410ece16a937a83470ca40d18a7c872f2264194c329002a26e2194d08303c10bee00a8a0485df0db40c5419b85f60bbc076819b07d62b7217dca15137228143bb83eb03c2254a177cc3d05aa2bd2173c3a710990b9611a83cb0ef20934136c23507961de482c81f70f8e09b413342139956084a0d1c05d0346281216ad26301d90b3e1b083e8859b1424578428f8ac64d6a13ececb1d921344762421da1f207440bc420b879246e20f9c36f1e51074e77b8ef5041e3be20d4c29303ba3c720c4c6a31805054684b91bb009a061a09dd097009a02ea086c52b02f903c61d78abe80bb03c40a8810d01da06640d1819f00ba498c46d8b1e80bb03b400a85810fe22a6c09d805c821b03b40a88065021a077c07e818901e1054607880ed0332068c0a89263167203b424b80bd810202f20a8c0f102a2067c2a69279100a1e8c575832915c5066e60280ec82a303c40cf80ed02a2498c0e9415181e2068c61e80f1033e068c0768c0515b9053e1f58a92821b029c24b8083017d03f6053893e81e303b400a80fd01e2498c086814f041604ee09d80831205053e02e8151032a2872086c01501fa03c4032820104f903c607680150b0204340788a330336298a086c0ed092e005403280a7127e0304147808303bd03f607e80151516053c54140fd81fa03b41f58015152503f607680fd092e03b4040801507ca02f452140fd802a0b3a076c01506f603f45478015059a03b40d4821d03be0e9c86391eb021a0d840f5892a821b141c16680ed035208740ef83a7248a217c00a837b021a47ac1e38167030203f42c0892b0ac64eec05281f522be15fc48a82870cc6469c1c384ab1bde293a0d4c37b002a2a1c00a805d06f629b400a81f3035103b6086819501d907ce00a80fd06f62a3c0868181002a03f416689af078a04d497b805d032a1bc41bd90db0d5e3c6c0f98620859b00541bd83e5021909f60ef8a6c84f7436c547410d802a09f4086837b14864bdc00a80fd06f6080426081df04f629ac50e8a6514ce0b9c528427ba5ee0dec00a8a87002a06a607e837b109e0e5c545848904f5043600a837b148609f400a80fd02d2250c1e780a70fc614ac29b810d26da0af417d82e5035200541bd8a93150e00541bd80fd14b22a3c2628a8283530ed45de9115035e030c0fc81a90c510a3e50e81a114c509f6166828f002a0dec0a8805d01fa09f416a8a39147a4e842a581f30aca290216ac01501fa0dec988884f072e09ea13ec28f002a0dec5218015091e0dec0a880fd262209f2147c28f021a00541bd8a43002a03f41bd82bd00ba18ec357835f0b02147c53f8f691f5a436c52d8a79052a2952147c28f059b0dec00a847d150d0a3e9b6810d11620054247837b02a203f41bd827d909e09ee07e837b151e1594549415180ba0194519410d802a0dec07681a114f903b600a837b145902763fe871f074205440b9862d00ce45e2038c0c3018a027c051807b05c2184a00ac07104a2078400a88b1276e01c413e8cab189a303423a8c48802b01c400a81a1184d01c603881e101da04340d58015032a1444274809d03c20e943158b2716ae41241aa80f5229641b2086c0ed00e200540ca81e1035613a4086814f16ad0436315828e81db09fc0f0827d035601c400a81a101da09ec04b810d18a2053c62d410d8d0e153c246810d051f153c28885870f821ff481e8c6484f722b48ae410d829e0ca43df87a511aa104463540ed8d0e153c14787b70b0e1f043fe903d187901c60f081ab03c222c400a809d00e209f204ec19502de11fa038c01503424c4414789390732078432483b30a9e09fc2b087b7121a161c34487bf0f821e9438f8765185e30cc0388097254602ec033807b00de05cc17080d5030e0de413381b30e8e4ca460140718b96235200ac1e121062b8c0f081ab15ce01c404e81e101da005424e8aa881db152c038809d03c22b0c5758aa9059a0ca404c8add0f7e4edc1ac901515a249a49b58af504f6053c565407195c607840d58ae70a22027449e81e104fa235c46e895b00e2152c246858715ba2bac56887bf0f961bb41c783390f4a1da438483db05de0a94246854b05aa03b43518481021a243c645409d95c607840d58583013a0b3456e8aeb24ee4bdc565814f15e910861a58420813b2b9c12881e1091a0b345618add15d62aa49db843b01322b4404e827b1596053c4588af48b072b8c0f081ab15ce07840d585830b8232ac56e45c183c209f44ad854b091a2b749888af50aca2bc22c1c1e111ae09f44ad8ae70a96123448e87cb0e122b0c559856d871e0a5c92343d5a3b241e41bc888e81db141c35183d501d90b56351850705aa1eea262c56d098915d61e087ec887f157c21f4255873e0952189d3a70e910bee007831281db152c17d40dd81da03721dfc3bf0c6d084e1d382128ae30fec42544dd925223e20e5c1cb1155123e1bd858288a315c42ba439791e21ac206dc0db177101c6120807080bb0ae402e427b857209ea1bdc13d09b9))) (q (q (ReplayFast.packedGroup 6 0x2df2248c0151701123e00a8b90891b005456d4489802a2b22241c0151561120600a8b8888ff00545c2447d802a124223ac01518c111ce00a8c1287d700545c543e5802a2f42172c01517a50ad600a8bc4856700545a441c7802a2fd207fc01516a5023600a8c58801f07a41e5808d276608d499381c7049a1de400782610cba08a2007c911056a02a499383cb177e02340e383b5049a0acc45480a1276608d43bc83a507ca0d4481b801704d2071407f800f05ca189c0f491b70f22094427a89ad07d619fc34187f687d70acc38590cf232604ca1f2c911264e023411a81c7049a0f2c5df83b5056622a49d98779074a09a415a800f002e02a405082e503d208b2172c2b303d20f2c11186630cca1aa487291b702664f3c9e08a08856b023413481c5264e071c12682b3122207a417282230cca439406282b485cb07a41168015011a09a40e283cb276608d499381c7049a1de41d28bbf076a0acc454891106a21ac417286790dee1734062825e85cb0b9405385cd09350b9633382e5075712643f842e5815e01343c888e5204d0ad6176903e838f191499b408d9222016c046816707620ef40e382e484bf28140cb89d0811b0054993808d04be0eac1d2836f122207a41f290d310da00cc01782290f32198c33286b1236e0ad41f590271106399406c8be7090e2f921f5c47315a50ad61f582b488e739944d8848713650ad65758ae7056a2b8a1f5c015033a1ac21f2c015264e023412f83a5122207a4053873901721ac4114866307ca06740cb8a9f15420ad455143e595ba0054358825103221cd459782b5890e3992046c91100b64c9c11a83cb077a099c0e38031049a023415a892c877b18b4322800305c90ee62bd8ed51a36139a1dac6d70db20502197c9d7065e27d21d9c36d22ed0ebe1bc823710250c9e00a8c1b064e2ff2178c5190fb50916467824904963a3a0dcc55d1a850466032804f802a013c08c824500162fe45768c67067240f43fd88070ed21c240c981b9169a2f5c1fb87e3182e067c9a4424590ce0ecc08cc015048a002c02786f7054e084c08c83f702ff067c3578e8882330a9c08c8015033e1abc0bf8fa08233005419c800b048204646368bdb094a3162122c867048a0ebc0c982f116ad0ebe57a82f18a3a2b7a122c04f05e20ce41208245207a1fec40387690e12064c0dc8b1d0a3a155c24c8595018a030c680853500b603cc3d7815910e6040491d8b2a848b013c1788aa9077a09145618aeb093214742ab886b0b3614d41d785bf02261abc2848ae30daa203a1d7c24115ce1c3c56883cb018a25243d742458d1a0ce414a81b9094a0914662878115ce2b44316874d0a3a21bc03384ef0f0a408c1d74397809a40ea178c3b515950a9e00a875280e30054579404f809e00546348af1032612645a8857b10d5013e00a8397009e31b4027839715ea219c0c98b56809f0ee41cb82a70aaa40f43fd88070f4a1c2402783e506720e3c0388485092e00545da8c6318b2312c46b8573087610442408bdb090609dc8554071802a2ed446b8bdb0ada2e4c49e8071033e140c17843e5802a167a027c867054e40f40c987fb0aaa058424c87690da21474435856b162a2d2c0d58b45087614a40278b2b0d461eec26782f0809f013c59e850b0b090a9e00a82a715e50f6e28582f0854f219c24c851d0d1a2afc55481ab15ce15443c487fb10021da4381881515a2013c55982a715c50ee600a8bfd1596219c1da404f818a013c81143b583262c9a1d9caf103262d421cbc01500162cb44748b1503262afa0efc08514224a840ef929e86f7021450880ef21fa4a3428c8d130d3647440ac914f00ea047a1b5c01517464d345f44329802a178a121c0150ca22fa419e8b8083330054625411d8cd223ca06ec4f504a1035e06e80d6810b33444f9811d010a0fcc0ca411d823a02140ca8199099a1abc22789d1079e283c28e8151101e28220ccca05023a496450a868d0da20ef40b18339071e27e4152881521061dac4f387650df2090c122411d940a02140ca91f90332420c0bd928d06e204744e883bd0651047628e811c8653282c9788551219a20ec9c6879b13b50bee1dc824485cf005463642d5802a2e4a154c01516a909161cd83db103e148c12242a78a16141210dc015176902160ca905d010a27ca109c01517f90216042819501de06da0f0d1070316077e1b69076836f15742bd871110d2402a0d1c01518350686357819f1f4104260b1839b0da20a941b5936a810b2744042908307a626340848199010a242c28e908306720e6c368883b07b6279c2a8877f141604742394109802a273400a8199010a444c0b1839b0da227b441b868d0672283404c9083251a27940338233052a06e441d8cc50efe1e04290862f202a1d543b8874d0eca1c3448090ef05520a9c64f81090ca606da08ed28d01de044c226811d02b103f600a80fc833f005497d419b802a2f6a0ccd2591429065600a8a1281fb086c5ce40ed802a318a042ccc31409019600a8c3a80bb30c400ac05d00ca221c032801503c2068484189b880cb017407e816f10ee01940f082fb24ee1e2c00a8085142203b40cc89f280cb065403282fb03c20e948b58015010a2844076819988ea27e20cac19501f903b607e819910ea03b40cf814f01fa067c53e819981fa00540f082fb032a) (ReplayFast.packedGroup 6 0xdfc1c3823505020a0c18e8307092e049c31686e106ce1482093c55f0db619cc21f80c90946049c2bf85470b522122183c6490da60c160b7903d0ad909b618a83df060604cc1e5826d060a1a12136c31507be0c0c09983cb0ef209b41448025060d09b618a80f1060604cc05280a107be09b42e1834d069e471c1e582850cce197c331824d063a0454158892d087e102c36992490bc909b61e5826d077a0a14363831c86070c541e5873107520c0c2ce931c86070c5407885c3069a0d3c8e383cb06060f9c1b891e70e9e05bc18984c3818619941084303a38e0c541a6874f01e21cc42b4830302de170c1a783cb07be255c4938793051a030c1c283870cde19b436990210d1245c426185e50816253a369c64906cf0e842aa88050e0e0d9c400876702de15b418983f502e21b4a1b3c16f06ce05ca398c3cb06160a1c14583710e61170e053915d0b860c2c1b885b10e63249c8f5472fa56a470c2f7ce0f1c4a081c6fc45c38796029c8ae830b11290d9e06c856c81e30d9c37a82d9238e2b2c8e38315069a0d9c9098499022a0b648eb80f0822b43e406240f18db61a340788af115662b8c08a86d50c2a3cec79b85a984f2440a1b3c36705b201c21b3c36702020ea4495807086cf0c542e18367012e01c42f783a9125516762d4859c8bdf0c2c49845c3825a01c21b3c36706290ea618a834f238e495c0528568871b1b6c10982d50436023434681b50c6a3bf42bb8efa86cf0d3418f91c700e2137493182a904260b5410d808d0d1a218c1cd81b50c6a154466b88ef0ff60d9c91f4315879646d41f483150dea01c218ad0c707520fa418a83178dea0b9a18ac5ef062a431c1b891e7012e0f2c1b78317020207541c683e922a2170c37a82a90d1a40f43fd8801202a1d9c39783670e551cbe43181848e570b54492821a8bdf0fa437a91c704250c5618a83e88adb15b40c88488862b431c1e5836f062a0a14493431b879648ba0bec2ab079605f48ba82e325c20c6c34a85ee8ad30f2c2b4470f833a2812386c61912111c2e385870d1fde109c7e6470d885e10ac7e4470b9fae3f0421a8fe28e131634272432b86560cdc2e547058da20b9a381c5610a9a0c842e046fd80160b9a37cc1db11291bc64428b408ddb1bac2178e668dd7182421c842d1c991ba603286e7833a01c229cc5391542067459746d99546065c56b452d8a5a460a2f5c345115d16f639a8a268a6714cc44e8889116916ce56e81911671150e6de8dc1086a371229cc1970a7115060ce82cc8a73064456a4483892206742414533913a38f42138e4c8a630e142de452f8a5e458a265c52f2291130e1e586fc898301c42908465833a0192231c03322c906260c48c368707480c32442f7928614ac66940eb8a8615ec2ae85eb01d61ed43c642cf88060b3a14dc033018900ee05c803b2386088c1f4859102910456575841115c5038e08a80e32505083e2bc86f50ab20bda0ddc1b5042504ce099820f02d60dcc0b4892d014a01ac922802f055a4b7485086488267083c0b5837302d20f1c0dd892d014a01ac1f0802f00660ab432490a102664b741a4830b03fe059c299854102d2130c28b83128377083c1b982df02ce05a40dd41ff947607fc002831a841f083c1ac834f070a05a41e3829b0512422402584cb0fa6180403580331396094214dc169041e0d641c183c706e60f9c1a787ff236e09441aa866305360b521c1c37305bf1bd48f5429b93c645ec4e5423f80d60c6c1c28373000618b41338744841f0f1c1b983e083ff28ec9858ca31906083c644417d8706000416f400d8f66003436c410d84260b9c40b82d4801b0e9c00681ff047e05f429587cd02190036006829b22b90036006806d00f20b8414d80c3021b043499d429b81460a6a006c3c9074e05dc0be852b25a6062c04f800d01d622e211fc0c503ff0fbc09683a7248a0f2403c833500fe01b41768531056208fc2d985ab0d5607fa086c46509820f241d382bd033e118c8ae818b01720432231c3c9201a118c8af93c70a564b4c05c902c88c71abc232900d117219bc06485390e5e14ac83384630c921b9628f84771cd91b66232819488c7118c28f86d789ea066229cc3c925a600340c5453187920e9c0b3853925a6062c067800d071614c48af453987920e9c29585390196457a369c68d067d036e0e3856d0132036a06bc7f901ad1b36358819506861b3436e82d48d631ac429046cd8672084a358c34500c91aa62ea85db0cf10b4603d82d083bb0ad40ee85be8d37020c325849708e11a1e24a843e802b00548894683802a1d2a329c0150ed9194600a92c4801700540054649802a1ac2320c0150e610c8e00a83228c7b00549b44637802a4d12319c015268118c600a931a8c5f00548e4462b802a4b22314c015259d188600a8a3e8c2700545cc45ed802a2c6a2f1c01514b9178600a8c568bb3005462745cd802a2f022e5c01517c1170600a8c0e8b7f0054600459f802a314a2c3c0151869161600a8c688b0700545534581802a2d0a2b6c015164915ae00a8a7a8acb005461c4561802a30aa2a7c0151849153600a8bf08a9700545344537802a2fa2291c01514e1148600a8a908a2300545ce4509802a2c42283c015175d141600a8ba289df005452644e9802a2e3a267c01516e9131600a8b70893b00545b2449b802a)) (q (ReplayFast.packedGroup 6 0x19b411780c317da032e10c82d48087009407183dd008608d41d2810d04ca01ec9db82670cda030c04b865f0c5a000c2e288d7063e032c1c580cf01b90436000804306b2038c1ee93b7021a047c3339226823f000411a83a523ce422409985a10716072c0eb410d808608d446b93b706b2038c1ee831f074a185c00d811f012e0294333838b0ea2033c06580dd82b20aa410981a305e614642c2404399864edc18981ab21760d6407183dd074a01c41d0804300f601bc0868001235e09640eb81210b4a02e408f838b056e0374067915d055103760eb88fd261646bc0c080dd0a060b5427e82510502036a08fc1ff05a903760eb85a1261645ec06e841d0a7e047c4508892821b010c037807b276e0c4c66181ab01c6002c03883a102c21c141ac83a5027602e4336866f04ce08c41c287d5075e0aa4319810d02aa060c10981a30336069416a4183833e0b5408f92c109fa25dc0c181d282ab4a2c0fe84ff04f20552086c025021a4a2c0fe82790a3205560cf83931d09043628c857f21c6043209dc04300f64edc071800b06b20f741d280c317da048409d862d0c8a0974001802507161a04086413b86b2010c03d812100de4edc0d580e307ba0e94133837f047204ec0aa80c317da002c881810c82ab0d64021807b276e030c5f68121001609e4086413b8ce6196c2d086051046094420685328243098c985835c8087038c1d28043024209aa021d3b70626330c071807106b20f7418f8241035a140c0aa8153018a02ec333866d0cde025c5f6826922f614640cf813b00860e6c8c085350a560e3c264439b833e1abc15482510f06386c73b90b9121e126c341857509d106b611b835901c606b465580c50cda19bc134917b0176037405b841b05d106b606280e306b219b4337813b04d245ec36b40e381c60f540ca40e3832a0e948f5819b074a37340d183a507ce0fa41aa831f23d64c7c8ec8dcd06ee002c03882a90426194407682e707421554152868d013248a42c2851901c613fc75d8379082a06b490e83b2835b019c0d6918501aa1c840b943938d1a084a1c7c689249d071e1f581c7036a141a1c6c3c70a250da6320856086cf3344260433f872a0e7c282433d84620da4119819b05f20f3c37c43298aa218c491a863504350c5618a85370726122218ac38f0732123207ec0fd0b950c4e16682e6861f15f427642cf8afa028c8e542cd8016065212ac063095507b67f58ffb085e3f7a098c6090dd61bb472540d3893227dc01dc3c707ce0dbc8ee80f103da0b3c91682550076156424a86f324a214bc29a813508de034c156403b878e0f9c1b880f1059e48b41668303242609541ba837307d241e48ee803b026a1d0c0988017012602ec327822111be1c2489a825080770f1c166864901e20b3c0f683e706e20dbc1f4830f044200ec143923112590c3e1e383e706e203c4167922d060609548ee864e8607424c84a403b84aa03c41e382cf03da0f9c1b8840307d2484c110803b050d0b363248255078e0f9c07882cf245a07b41b8840307d2484c83c91dd0186028406280930e8600c4181822121320a2432e8251110604fc1668ddb1b9e09246e54303818a030c050809300624774114910b0a660942166cabf01b20644583425584aa03c41e381ed07ce0dbc8ee91d7026a48c4496893684ab00cc2d741ed9e3203c41e382cf23ae155c1f3837506e60dc41f491dd04aa1bcc0f685990b2e1b5425b82cd0142237c110864e859b0a3446880ba84ab24dc90483c720f2475c1f3837106de03c435790cf059e0fa48ee8589096e11ec3578255049a186c33c86430c92094438582cd0322241c5a8425592460a220f6c4ab23b5050e2d290a681e3049c7908127069a126418f8255028603c435083030d1a1bd40f6859b0a06493c5594303869a049c1e393b903da2e52164c1910c9109b606c83f884ab0fcc09341438286049c8e383f31595050e8e38143024e477412a834d15f607b61a780f1061a0d3409391c7078e12643ee86f503da04548808603224e47b20a1c255069e050a12acf21024d050e8e3819114d9049e8e382130506050c13681270dfa471c1cd8255092e0fec181858306521a3481e88010ece0b2406c83ed0c410c0e12a849702860c0c1f6852084ab023437e933d0506050c12a93b7060f1924182c2a906070644038425584aa086a141c26d01e20f1c2e186ff050509560a1826d0dfa20043b3839b0d1a0b54038872b036a0952141c7e3210e225212ac36904a9050e13681270dfa03c435091c7078e498c1d385e9236a13749ae8649061e0b5410d8213011a0e342a8925b0d1a2004258876702860cfa136d11b069a07a41e383e106e209b2093c3c7063e0fa41f08371024e07a4136c8f524d9049e8e38213067a0b52078c0f10016049c17340f1878e4ee4078826d07e62bd2136c0f1078e4ee48ee8b5703220c541a783c727722a4c078c315069e0d348e380f104da064449b8283050a471c18a834d23ba0f1c24c87dd0dea04542f78b028507471c18a834f069a07b61e3849905be1bd433a83710cee174414481ed0c3909b653685550742293c136850315060a0634685270dbd09b632484950f59049e18a834f0a420c0c093826d24260c5407885c3069a0d3c8e383670609049e0528133062a03c42e1855507420d341a791c70796) (ReplayFast.packedGroup 6 0x4be09780a503ea15a20d6c6530c260a5c24e41a59372064c502419993fe064c4d9418f859a1bda0c3d1c10c9202044d0411781c610641b281168183018c06041839082030a05bc11701c5004600b8011016d05fe0ab86490c7611a20bec15f018905ee34780e282db0d1c0f24165894613220a0c0e30a86108c44141318ab60b32000c0010f22116484d412d8822038a06bc5490aaa154c45285e080771bd401d40b1889e2842055c0e3003e0f3c0b4812d015602c40988559092622ec06b836306be0a840a090970d5e33441578165042a101c87480330266402438641658cb2186430741558d22055474882491d510556123824b1e71052612490c082830f3c09884930162156445d80d706be063c00f814081af15ec8c090d48163007c0ca84930ab2035c1e7801f01624a7c45d8a11043e113c71183d91409035e058801f0262156424988bb01ad050606589a0816304c40a0857b0ab216640968141029202ac84c8117003e02c450886af089e38ca058c4090161052605583cf08c246dc0a883030ce615f41b8864703160f8420f882d0ded05062498131803e0652096c3cf1daa007c187812d14221b5418986db033e1abc37b8fe9082203b2096c01f19920652094c129068e0d0c1988a6e825317ac40441179c564a5c71340d791862312053c0e311ca1e44108409b8a460c842a5405d8262038a00fc09b00ba0a0c100800d079e029c80c852b0a6a007c3f180c30176125c06b823b129e22e40a987ae81af477402e82830fc6026c00f8201001a029c06191bb03aa0e34332835902821a6204dd1dd00ba0a0c00f80a70d5e067c1e790190fc60f841f4837103aa0e3427b86670cc62534071851f151a07b202ed1dd00ca007c8ee80a701364a8c02e800b0dee067c3578fa107b238d204dc09b039a007c05387e301ae403445c894f19a2026a06bd1dd014e1b8c324812d0dce4774032409b80ba1f8c8ee80a7022e026c096875d0252048c37182c70c92035c0a48537091a0364423874f06d63b7a0a4d1dd0136045c05386e30c9204b4373409b822e477404d8520822f007c3f191dd014e044408b81488137477403291dd06560c4c1ca813d014e130449f82f70436023404d82990651017605391dd063e0174102875d062605540b6817b127e0bdc324833f00ca086c04dc0a723ba18c4189800b0e0a1f8c080801f0302084c2c281a3011a0a94194863524b61fec3b482fd067a0be4352877103b605942d8809b19de197c673417ba3ba0554260416d803e1f8c02e875d02aa22e480680a7039a33444a7415580ba007c3f191dd014e044408b8357029302ec19a811880bb007c8ee800b0dee05fc05391dd025a0fdc02e80c28283038c05d80330a3e13d209dc1e3211604ce29980e2824f13d4071412189c2149426f411f89921aec3c3410b8a2a038e08580e3184d043625388e681c70434071411d87460f242bd929b19924f0c37a82df07c6450a086c6070331042e504819902160944071851b2542126429684fa82174f2407182510332282410b910081c7042c541819904a2038c571819d184e282424c82fe8217066412888671411038e62480e3010a20c412840e381c630340cc8a8306660944006857b1412309c4a18a75179e2ea44718499189a129405e8c4081c7094415e8a0881bb0cec4f840d781ae0d0419d853681af124419b84ce819f2ccc0c88ad881971c3c4dc409d873e0a6440d405d801603c437b84970c921ac41e587f1014e223428f84771f5e120c0c3830b0b62199495a404f80161bda010c0210016049c37b4021819e017406b834b07961e4c01081f501c2013c0f481f70daa00941fb849701ba02e404e806b087a15fc49681cf055e18740a086710c46032a06ec2ab07961e4c146837125c2187406e40cf809e00840f4802507ee125c14286650afe033c071816d01762344065c34b01ea032c0ab90e306221afa071c6d5004207a40278285019e035c33283f701bb02ec4a780330c9d033e3a784c305a901762428497024e013c02e83cb019e0a341b8817a819f02e4946409d861a0c4406e404f804207a40058127004a125c49d8421009e0c542b2854f0b0e14dc24890bb0139008609380250796008482c8739127610843338665009e4ad42484021824e125c242800b019e1bdc01040cf824e1b741a8882700b900861e580210512199495a82d48043049c24b848506e200841a5817b00bb002c027856500ba1584282853706d2079a010c23b06e20dfc093800b249a089c8a680210d420fc4067824301c6013c10c836b2386379a067c37f249a08f411d83710796038497a92e102fa1a5412680ce81c71244247847f090213a4267855107b503760798156819f182c2fe90590c9a19c2065c149203e1922021c0430329027628582808087010c966927706aa4edc04e83530552068c16a80ed03360264198821917da36c204ec04320924b3493b835501c619a433783b3018601bc14f80f502ad010e9db8cc301c60e94021904f218e0de41db83c9019e06ac18990bb00e20aa443180cb01ba19a433783b3018601bc04b80b7053e0bc40ab80d5013a1ca40c281a30216161206ec3a501c64edc02190c7209e0de406781ab0196241483d8401064e25840cc40cb823a46bc06540cf8086413c1bc83a504ce431c9db80e30cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x31403386fd019315542598725100e0be481040ab80160af403892a7238e0f3482786fd01560f8406486a108ee084c17c844681bb051471640cd80120222064c3ef03e6048c04440ab8426086c04682f904d9016602c811881530f64712408f83fe39ba044c4970951021e0cb8a0480eb046c047833906f6023c19c80890ace003404387bd237a2074805807509d60d8c4e981291c21021e04783390af60db40c6929b0152021c22687c901564cd2054c08f0926023c8a7836d0af6062c064838d253606341b883390ace43543ec8341254e0c8a047c08f0236420c2bd855d03be037c388900b00f201b417082ee811f046c05481b901ca03dc04787b5126d023e06e80a9037203dc42883ad237a1574324800d02ce075c06681e120ee023c35a83831daa017c1be84e481bb02a44288368819b274c86f87e68153046c05485af023602a403c806d022e00343e4835b039e007c0eb855d043a15ec32480eb0932030c3da80dd019a1b1471840dd97da03ac45180dc822f15741be837509ce402a06ecb6701d609246f340a983ae046c2ae8649001a04dc4e987e70f2a0f3c0ea80a9060603740ba81ad1422089c408934306ca045c2c88e2c83b70cfc72e41ad801a04dc0eb811b0f72274a0bac00d026e192406e83651c6903761ec80dd13b104de0eb811b03c204dc02481db0aba41dc0ba8649001a0d940d6413783ae046c0f0855d0af61924006818d0f1a2074978938b06b604dc28b838283c315742bd81e083b70dac712811b0e2246f41b6838d0b2219bc08d91bd06da1c440ed849f02a209321c6c4af03b50e0e708814b1c310dae08d8711019246f41b8836d0af615743c69061039e075c00690d50fb212dc19192a70682192408b92a721aa12ec1cb86730ec644da1a0c47108de19a4887847b02650c8e28b8136839f003408d81cf103a0d6c29d86490aba402c8de83230186169c70881451b9d0c8e24c811a839f046c00682bd06b6126419c8649018a05d40d6ce11028e36e208dc1d7001a0dac0ca801f02360eb441882bd06460d6c0dd81ad001637940e785710705046e0eb836b032a14ec00f800b02361924173821b05aa066c046834109490e2e2b190dd10650e0e240849d091e1294262411b803e06b408d935d06ff37940ddc21b03760b520ebc1d726da06521b5c00d00c9075e53a83b1103a0dfc0068089210619240eb836b06c638421bfca7513b50dae53a89db001a1c8c53a88d914090da6006836286bb1cec2f341ff9cae07fc72342758c3e09d42fa865486a738e472481ff1cb10d2e27891f28217042c346891a86871a34365433f9c9e07f471f4339892a23b2013c027186e12642ae915f0dea166c25b82af065f0cbc732402782de009a05ec1970211009e0138af1017a065c594803a817b126419c80bd16a10ce6668936d0dde2d445d98c5518d62fec00f8339094a2f62013c0270aae1264578936d0fb233442cd852f0a3a210c3248197169e2d1c5878b230d1a1bc431a82391fee15dc7f94027804e2bc2067c0cf032e0674552433d9b8a08546df43379c56389c1188e2e8667065c5a24291a3e645548dd82908663087c6f7432f9cae07f4723432b84623972194cc3d16fe18d45ae43279ce2393c10b8e6881c739a471f80e31ce10c967278e6903fe38fa190c5c90b9e3f1a016cded005a38e2178c2f11c850c562bd83cd07de062c0918686861f1cd436c42fb8552064c03242b5835a0ad4282829309210a8e10f81ed0d9d0486096822702410a0e0c78f7484a31a3417d420f87860a8a04dc09b061e15aa0b9c6390185053e3b084f9191904264d0803b841e14840848a430c92202c3778a93003e297c01d8a7d029e296414a8391077612542ac90d50af605a4033808100fa1f245168a730aaa0cb414190ab103e18b43c086890e3e04340b9802501aa4cc2107c3830a41053e29092050c9104263248109145a23fc4d041098076064c53e403b8c92053c01d8a5f062a296429086490dea124c0848a7307c629b448b8a4f26ca06d614981b48213148437a803b14be2a2c1288a4301320c5452c82330c92083c547936b02121cb45368759112e0efc527403b8a4200ec4d043158c92148490289a084a3148434b8648849b0944126820101c63dfa0dac1b51bc90c3e04d85bf064a14da127c24f08aa13542688f0c85ff1aa49c942fd9cde39e410b8e5685f3084c34682e6810b021450842f7a63a0e941bc88f285e739140fe8e54858f017c16342f19ca607f473042df847608d404542c788b61102162ce17042238520ccc19913910ade2bc909a855f1cf406142ab84420172150c1911371031e2ae8085240e2842014cf1b200a3bcc7a180c7027e00a214fc42502650a260c98069107e17b2141c9410dc10a0602e84b50265098e0c989d884b30a2c4e94155858a1404108815484a33dec7c081ff1f1d09367bc82171eed092e37b82728487010c10d40e3886e038a11cc48701c508c621a80e2844f1434071421f8a16038a10bc43101c5085621780e2842310b407142018856038a0ffc42901c507f621380e283ef10e407141ed8c2a038a0f2c3870a6104261e0810883b703e41dc41d7840a0cba0eac23510f503ae09e841881bf037c07541d391c6002a013c0270015073e1028834839b18fc0bd41cb8866038a04dc32b0135) (ReplayFast.packedGroup 6 0xe9c4db89b1136626ac0f38abe80d3006c24980290c92064400589b90036124c01486f500160fcc8eb81810166192450881351d710156005801b092600a415086488083006c03391c1092600a4324800b054100a600d84930082002c37a80c7057e006c9428f21069e1bd490983550082019c1d287dd06f209948d783b30cc2060400580b300aa124c014827313a9010600d8f21250a0d5400586f50926010402a802913b5015633582f68083006c37a800b018e124c0488daa8037002c0ca40138b0201642e0400f85ca007c159400b8932002c173801b0932004c03280410932066c00780410026126402a84a5107e0a240338071251a1ac202ac295001e1b440098499092e17642c081630132065c14e864919a203bc946854d00ce02e475b82bb0f0224ca007c0410026126424b800f03360a5402a85d900d201c40ce864907ae09fc84b859f025a063c7c2406980b201542e0829519a21534381825080ab0164252883f00d201c466888310135010624c8497011a12641898485001e01b424c800f04361264189863524b6200c3d080ed09320c4c2a884850876114c0339129125e02ea009c01309320104007848506260aa4006806c8027010424c8055062615443688497001e12140c08163078202849dd892b19a2330c43180670026192410d8103073e18d492d87fb100640543d0818508a6036c21d82a50eae0b92050c04109320c4c007848500db01c42a8821b014203b202ac0410932002c007848500aa01c405380f100b201b42a980ff0a12028415940a78aa60c4c2398511014310ec8e6406d80821264038800b001e471c0cd83c300da4d8c18b809584360e74109406d892e0b2202ac0410932002c00784850ac64eec66883a72016019c10d805508760b9c09582128027004c16c831903d60d8202ac4990016003c2398475078a1e7431a907903a2071c3368df28083126424b808c8043496c046401b8932003c10d4011a2160042009c01301e2007c24c800b092e015400d92b300821bdc014401b8cca01541e5879300420a2c0fa80f30035015600980f100a9008600980f1003e126405280a1004203cc3f84055803e0eaa00dc4990035008600980f1003e12643f8801b88ae0082009c563002602e449781788027004c1e5831b050e0a343cd86570036127c05d807900da23040d782dc8037007c24c857f0ac6059c1c580bb06ea0b1c89183348027158c0b3801f092e12641b88387047608f4220801b017201e4805838b01ce07d43328013052215fc25584bd024d006e1b89356802704bc46084f100a9003e24c8013001e4db400d87f0801f004c0078499092e01d4374801b0c91004e009800f0932025402c804e812b126424b936d00860c1a027c01f105d004e9b684850932125c0058013009e006c04a80a70932003c32840a7809e383c33781ed1c0d025602c809504261fc41f183490419025602c80710c920cec04a80d7032203fc0f6810a812b01643f8401b8932010c00586f70035013e24c800f05a9004e007849905aa013c9098095003e003c24b84990036192410c80a70025013e333866d009d029e03f83b108d617748298176812b19ac332804fa0b20a2c05c83b28053029c88592b480371264021801b127601c400f849905f5006e24c800f05aa1264021819b1c4a0a5c03240118f22049a007c00f0cce198424c84970036010c1d2914507ce192400883b28037126400d936d015601c200dc01b093201c4014827f05f500a624c804f0231006e03f83b1051d003e007801b0932002c37b80a900c9003e05a801b0932002c37b800f040a125c7418e3506a202543c8802905fa468c1c440959c4a395c1028241011e391c0a982011bc239e40228221012a383a014c4b5096e054c28c819f0d5e00a205ac49926da01c400d80ab892e1194324404f86ae03d469b866b0e81006e0278499092e010c324800f00360d34055819b060a02d435c819f0d5e147c23b8f931ffa09dc76840b5874a4514337866d0932010c24b80b9013e09a43c881c5024e0bd428f40ab892e12640218649003e0c1200dc4970932010c32483e90cda413c8bc83c9002301fc182400f8932442c00d800f045a1c4c055400f816a442c24c800f20ea070c0de866b0e2618fc8cd826916764b5403f87f0801f02d400d910b0932002c24b80df00b2003c1a8819b01ca17fc0f88671049607141308301009a00442dd81770fe1039688582e90495037e05a8499092e0d7c07280df03350396885800b046a416414586d5014202941b682e901e614642008279098d037e24c801b2216002c137824b0e260ba439e882b0ce208a42d6827f07a2004412d40b58036126424b8043074a45143248305009f01fc9dd401ba21619bc1168229038a013c8858499092e010c00d8649033602d413983dd017601fc037830505ea054205ac499092e010c32483a50172013439e80b50cda45149dd8304816b0e941358417046e0bd4008404f8932013a055c28b04e6066a02cc195254e02ac15e807108ca02ac15e80590a4102ae00f83cd07de02ac05a81088157002c8e392a7057a01c4055831f01be1bf4109855502c21c1406c8585011a0be4076850f08761e2492785730ff62004294871909ae053206fc00b238e0fbc15e8071092e1b8c04f80cd0f6a0bb4158923101aa)) (q (ReplayFast.packedGroup 6 0x53e0f0800e804f009c0074137a50a003a097c2b7001d04ae430800e824b061c007411d823a003a08dc8cd001d034e069800e8233494400741178a5e003a08ac687001d0446265800e821706e40074103836e003a07fc917001d03f648c800e81ef1f2400740f3903a003a078c271001d03be44d800e81db221400740e78fce003a072c5fb001d0146028800e81c3478400740dfa786003a01cc039001d0376664800e81b73b5400740d7a3ae003a066d1f9001d0326883800e818f3c8400740bba202003a05cd0d5001d02d62bc800e815b162c00740ab8a2e003a054c51d001d029e28d800e813f155c007409d8dde003a04cc57b001d025637a800e8123124c007408d8b36003a03fc599001d01ee2cb800e80f3165400740718b26003a033c591001d01962c7800e80c3163400740598aba003a029c559001d010e10280528043391473182311ced007610a8e6280330a6c0994015934a098c4dd4013802a37940098e10802b00744514013841237ea007c059001e004c00a801900421dec0ca81910075008600a80590c66004c0c88019001e0c4c0ca800b08a20424824837706aa0e8c07a82e302ae1a24080902101861fec04b923e801f003c154800f002a004c0b78019060a0084121800f032a19240d583f48043003c009816f060a065401d8013002a0c4c109903d10021d9c3fd876904820e840d180150032065400582cd04260be440a926b0b0a06ec28c84da802701c400a8019032a004c661803a802700540ca83130016068c00782a9020618cc00c819524c6218c00782a9032a030c062809700fe06143938012802b00548e38015032a03c40cd8021008601c41098061001e18ac16682e704360e740464061808601c41098399001e18dc1668015032a03c40cd83c50e0a008400582a905ce086c0c8903d046600ec3fd834f202a0f8443180ed01322404107810105261e9c16a81ef10e60312021c015032a03c40cd8021074e1e749ae821305aa06d410d4015802a0192010c021001e0aa40ca81ab0c9206449b68070804300549db8064802b0654005800f002a281c15340158042010c00a831307a60064048821b011a1b3404e402180860054010831307a60b340ca80190dee086c04682d50d9a18d436e83511f6a0be455c856f1f71010e010800f00860aa200ac0210626003c15480150087010c5d58194802b086c0cd8295001e00540468551107e20ec033806124f6084a030c07107a6003c056828905390086290800f032e0aa200cc05900320c4c032802100c2068c0ca819300e224ec03c80970b0a06549b587290ffa23fc0094079832a002c0614061832a008402c800b00ca064c062807100f2020444f4059801e0aa200cc00f00320aa2029c17b19764b02027c2c51c31006602782cd0031013e03281950016066c14a821b140e010e0c980708043003c03282a9032e1482009c0210435003e02c8013001e063c358836706be38d2007c19500860b3c009800b00b20c4c368801f001a082c35c8071033604940b083a10aaa068c3da80cd018a1924033804f0466003c06c932d0e3a12ca007c00f0792404c109404f832a002c02186b9041604943da88fb0435010e02c801302121abc0cf86e4802709fc0ca8059001e010c00988310231010e00580c30146027c00f835701c2055c170934f25b20722009c00f032a002c06280670186028c02c8313003e0b3400683c9202641341ac8071033618a406480d502ae044404480950119003e16a80a7032a002c0078013022a016402780430176086c0dd81a880870654005800f0026045402c801f01fa17346f282930a21004e00780a7008602a2007c2d5032a029c8088059009e0f240b4800f00a608dc030825305ea1abc0cf806f0f1e004c6fb82071c1901be00580c480c3014c0078195001609740624053801e029c1e48195080640441d18059009e002c40c81690596215413280130cd201ec03780530d65003e0ca800b003e03140308625001d0186030800f80b20654053804f0156004c0b4814f0792002c06280c3013e20641d186b300fa0604007860d04720232030c1950016030c00f8db300c2168c2d580b480a7014c652400f832a003c1498506816b187433940ab832a029c80883c9001605a416580c5032a002c00f89a9211645b43394013814e0f240ca840300b2013c0058819003e0604055820b0d7204943da829b2582183404486691c3a384c2228013255e0f92055c0590d5e067c71140a7832a002c00f80b5056a029c02c8195003e02ac03a80b507ae07ec15a82d5032a002c06280c301721ed4018818f0bdd02e602c9189031e068205ac0ab032a002c05a80b9018645f43da40bb832a007c0cd40b985360b4205ac0ab032a01d413f8118815701d4055848309dd02ae02c83630c5e01d40388195003e02ac0ce85e3052e0a0a055c05906c618bc0ca800b003e077405a818f119602aa05ac059032a007c0ee862f06c6474c055c18f1ea502a602c83c906c2413a053c11506fd02860fe8dd4813708bc114835f03d207bc87040918c7a0164318406d80da164406e406d828a38aa01ac225045a00d48fb40698422072c71b405583222742020c26913cd006e00d818100160104034805507e6231a020c01b092600a4324819100821bd40058485078a471c3ee83e72772) (ReplayFast.packedGroup 6 0x9404f80ad094e034200cc00b01a6008401280ad013e01bc00c84a70f220a6c068c40d0b4603b4360854680e3002c05582ae8033002c0698095001602ac157800b01a60084000801900de02a432480ab0266034466880eb00e20d8c07b85390b66111406040eb825203dc0b640d1815219241b280eb01a10066037800b01a600840548649015a02ac0028163005e00c40a080010032060c0e9803f028e04fc0388365057203a40608dd31bd20ca4835816e81d300040fe844502ce10146f54019801602ac157801881c70d940758e2a815b002c0bf40138016009430883d301520d9435680e3096e0a6c8bd91650baa446425a84a701a6216c42b861d015a19a4331860101d2004c69a8ee71ede1a747b88467058211e40d88ac6802745ec35683d306ca004c1228467194e0924683401387a60d940098b6681d33d9c7988fa31dd63e947a682490582081c5ad40e381521ab41e9836501a3002c03880ab03050306054800b0306030406883d306ca334400580d30cc619a40c1803f01c60f4c71b8e4108f216f422486d881c7002c06180c50002334405180e90f6a05443a88023006219240ce82db157e37a414c85f881a3002c0c180d107b200fa068c00b030601c2060c3d306c604a4038ce2703fa38a201fce1303fa3852003c0c11c5500060388001007e076c6538e4f195239741088e69000e034c02bc0ad018a0a6c253846722c9001e000803f03b601c47278e5d042239a425b8ca9194e001c74080ad0cc639ec23c88531b8e36a48948056800f000401f81db00e2393c72e82111cd212dc8b280331b5200140038dc710221c52038c03f0002393c72e82151ce1015e0b889b2807f02440008071064e0c948d18da900161e446f98e1d04d2091c4f3400180020ff401f80e300ae01c60338e8080af00fc000832b1ce100fe2ff919b05d23a0401f8db50cc603240618e5d1bb622fc73d403f8cde3a02000c0011c7e39c42ea85ff007e0e04206403f80a617fc6548ca70c7e442c17480b51c1236d4055812f08b2117472e80711b52198c88c80571cf6081401f4001994e184471f8ca90272016c73481f71cba063c73e84bf1b8e034402984590336442c73f8e090326133405a80010a8e2384279810f1bb503462ef840d000e001441080d102ad066e02984590695064e50891bb09aa376a0c7c1390d8639a209cc4b51cfa04e46b5418d867a370200ec01d1ca905fe05680d282fb395410b8e7682e70bcc73141679c2a393c1248dea82970254046405b8016016c061411182d6128c233405b8222002c046829b018a016c169809f017205cc02e91650886198c0a5800b1cb238647348e6b1c96187c2f9847908fa1eac3f082750caa381413782d68297002c0468095018a044414d809f02e601748b28083010201e405a80b905a60b140a5817d1bda3974124816682fb052c0058111018a027c0b9808d00ba025414d9165010201e405a80b903c6088c0be80cf9c92033c084414b80160444062809f02e60b140468095053601748b28083010201e405a80b905a608447278167049237ac0f1822302fa38a40a5810882cf2afc10f8ba103262c3a08bc00b1c9104460b3800b0222023433492d1022e01a20b9c00b00f202d41574167801605ea08bc00b030103b60b38373070a1cdc13393a281a703b404680a902fe04240698b51004e064457840d382fe06345a580ed011a02a408b8109020a06340bf817301a60fa40c783c5069a0f9c1b78b8d03da3c5c8ac831d11ee012c061418f81da1abc36480ed011a02a40bf811702e6377a0c6c12d01da0abc72b411781da067c076808d033602a40bf82af034219240c7818d0472045a0d0c1a1088603b40cd811683430234054803a833f066c0bf8b38822f064456e808d013e045c4218c2e819f033c096830e83370234054803b02fe065c0ce8aa9032e02340bf809f022e210c1998b4b07a605fc157823903190656354840c831f30cc0cb8b4a831b3f640968187804e033a0b9c0d302e505fe04c8177813e01fa0b1c0090ea103060a38dc0804319a4010818700ce030409940f9833a26e2060c1870c5a000c0568065004a058c80340218042107c0c340b1810a05dc0584021830e030432480f902fe00820c2c825212d008603380bb0cd2021404a802102ef03340b040f9830e019c05d82af030e019c0bf86690265030607c818700ce0194334817f02ee04cc3168003004a0304271417781f205fc334818700ce0abc099413da252095440840f982fe19a40c380ad00ca019c0128133009a19a40bf818700ce01940568095027a02740c2813302ee063487580f919a2063c0a2833706ca08a418085b726a9063e6eb8dd3046237620c6c0ab030d061609e80ab030a44a445b92f10ec60a7a0c2c17703160f34010c6af016200820bfc095030e02b403384b70f220b4c0c29129015212d40bb818b031a0f34523817e831b439c0c54163894e001c0b140c18d8a030491b404d82d203240c5804d0e7a0f3c8a084e2830f19b4334818100b9061614d900680d30d4c03483531c7607f47254181817620840e6417784be1f3a0bac8c701661af20b7c207049216e46ff4163a46e151a0b0c1a513a1055e05a84ac80db27740c9806d05322afa0a9c21f025a07b47ed406d83260b6c556400f80da003a0a8c315001d))) (q (q (ReplayFast.packedGroup 6 0xc6184804706c500b60068032804f000c02d401f82d601ac156823e8023003400880d3141d006e0138a10802302540028011021230cc0cb819d068a283c5a58aeb26da23fc00f8bb118a212945ea4011813a3192006c01b012200140168075001a00c4072866f00221dcc0088099079a4a9c0c591bb0616049c3c88228806300d40058005003600b4006807500b20244033803d020622dc0bc810b03aa437c018809b0cca21c401b403d806a002c002801b005a00940068059013205a4048803d009a112c0c5814f266a0de41e685b700e6012c01f835f0c7602ac6e88a110d5e015201fc01b00ea22f43359074807b01242d3813c806b002c002801b005a003407380db02060f3401a806701f600de1af863b1c6900d600d80db079a00140068075012203943378773002308bc008822c805b00b400280910c92002c065402d80360264048800b012a0fa406e83c907ce0dc41ba8035005a018c4598627205a48dc2d185ab058619c4110861c806b025404c809f00f500b600d83c901be02640b4800500c2139440680ff0005006e005800501221924016801b010d00b600589d08053198c00bc00b01a5005608480058152005400580a114220054002866b0122002c00b87912346087c13480a2802f028400a80050c7e19bc04740058052028400a801723e6002c00280b1043e39b2002c0a1002a005c39e91bb019200a484b800522aa43ac0058095026e006c049867124360cc44dd4029802a02840058a10802f005400580a1002e033450886af089e00b200bc0150122049c3c880a100162844014802d006a005c0a98a0e806b02840058a11089e002c115835102e900b60be8e6c805300a405080150016284404880170d42049c3c88143006e0204355860b00da37bc236821709a600b2014c0a1002a049c048879102861abc01b822b06a244840ad4017814200540058085137626940148262802b02a400b808d002a01a402e866901de1e4401a4015814218fc05090eb0152016c0a58085002e05ec0c0805301de02e439e9097083a46ec2ed864b03f200140ac80f5131a07640218229002900d602d8155008100ce04a8676805739d472982151cc1005e05480a500b60284034805d014e00cc2ea80f11422005c01f8035049e00ac13e40358d5e17f401e81130c3a03d41a8901d02be05744488311006900fe052805d011a198c053801700b6028403482d3142200cc07885d5010a025c01f86af0bfa00f4089861d01ea0d4480e8b7b02ba22441018034807f025c02d824f007e0b7c9798693009e0f2c515403f80b6231a01ec08107fd005e02d80a500d20b4c053805d01e20234331801700ee00f405990cd007e1cfc8c291b302bd00f605280a100ba0234331809500b62844078808500b6066410f803c809f0a2c24582df0c02468413340178142029402e808d0cc6013c04a805b00d200cc07885d5010a4e5c96b808b002e02bc30e898d05162dec1558256815f180430c8258814f01a4231805c814b028402d8085014a016c9cb9096814b028402d8085014a455431f90c2814b016c0c240a1814e016c1bd80a0814714044f340a181ae029c04a827f00b60582049c355018d022604c81608107016404a81188103128433f811a80db21e46f5405f83fa36f202ace2909b238ca01cc0391ba900be0178dd6808f0f2409a403f809602ba01ccdd9042a375a017c0a11ba5000e0548003021100b66ec8e77227638ba001c02d0152000c05589db03da00bc4dc819d032228144e88039007e036408e89f2807f02ac6e291591b9100e600180df0202276c1a380ab1422140c06a814d0e2e1ea40908a0e805f000c4ed834703da02ac508802d0a0601d466889d113e6065c0828a0501c2035425c814d00721c6c50a87f5068500b605480030156140c50889db021200b403a8cd113a227cc1a38197020a281407080d50972053401c871b142a1fd434682a2805b000c4dc819d140a000c05580230152037c50889db089e031c07e811d012a0c2c397402380aa26e200cc09900fd004e0058009807e385a001c00b0186006400580a9001205ac2a280030c5a4e7c08a804921420422004c00b01a60254004800b004a006405680c50112028c052885300e2002c00c80c5010604ec03e80ad03a623fc0698443015202ac09986690cc645640b98023007e01b4016400980e2002c06980250032110c05680a90156027c00484a300de151c04080830276044422f81330cc602540e9915902e6008c01680c101d20ae4009402d831203dc2d98108804700040998ded1c2e00b472f81a7064209242f8868b224a19ec33e87df05e21c042e991970d3d006600580ab055e002c062800b01a204cc023800b01a602540688019004200940548649015a02ac331915900be0ae40498005004600bc01880011c2e397c0b98ded049217c430f81a70642070439986fb0cfa0bc488190e30c02104c85040938152192400580d30032034404a805f19a2011c056800b004a02a4055809f0186326c06790e3095605943da405f8016038a023c00b01a6025400c80a90c92038c04f800b01d6017c29e80d1015a024c0028163023e011c881409399a2002c069805f0a7a008404f8093021e0794807410f80be175c023861c81d7002c0698021234e19ca068c00b01a6008414d806f0f22) (ReplayFast.packedGroup 5 0x5600380050212000c07f80ca8017001c0058a14801f00240078095001a05da007c0050212001c00b832d05d6005450881070d46067400c86af000a3344007835f1f4e46ec783401380b2004a00ac00d0175002e004800d0262027403f4009802a002400180ff0015005600380b51421002e0038009016a026422780148013001c05a8009010a0222004c00b0132002200ac01b002a21740038a1080371abc0028135001e3c3c31f91550059000601080008033001c4dc4017800e2812009c00701f1000e0098003013200340284013802602541f4800d000a005c0928083074e006c1f383c5006221746f04017800e008c00a4013800a0046004800b800e02f4502400993a2001e00e80070016004c099400780160314014801f000e005c3348019004e0814009800b001200042e480111c6d00660148005004e004c00580c3004a088c05b8019007500a600f8007022d00966f581fd1bd1007e055805a803305140a3802f0b4e36fc02f8dc0802f004c005832e802700643c880170052016c005801300ca0084012829b018a030c339840d094e189c0768546802700643c8805b002e002c17f81950cee027c00180bf04520a14009841480330014084800b018a00a4012805b10a6002c06184b70032007a014c0ad00b50076038805a802f001401d800b0186005c005805b053645942ea80030c320ed405684b7018a015c08882ad00330124850401380160062008c44506b9003e00380371421001e02d800d081e001c09984a7015a00443b08013042a326c0078dec80271d84651800f1be100462078007001a016c09984b7031a0a040158003040a06cc0df822f04521ccc3f48011042a004c175830d061639dc01c85f70cfa13643534013801a04cc00986770cf21ffc16980be8027001404a835f0d5e334401f8e768023103c003800d00b6000c140802b036608a41178e5b0d6e44bc00e400f801a1e4423380c4800f00cc006840f00b6000c0098011001e00a40698205001a198c3348e5f000e000411182211bda05247014029801e00440068c9b006638e42078013000a016c001861b0c320ed4102809f015a1924221869b002e19a40628001021a4024998807d0b8e0d74386869503b237b2007c005021200cc008805b0006005c2078013040a016c281800d0cc619a406180c51cbe00042d3802f001e01148d982211bda16d47014011806600a401a80108067016c001861b001a00cc14d840c8067001402d80030c3618641da80ad00de214c0b48011025a00f404a8032807b027c01e403f8312150413d403d815a003403f4037825a004201ac47903fa3902019c1870211)) (q (ReplayFast.packedGroup 1 0x1400180ff00220024003800301fe002c006800502d20f3494d818b01b6048c0848a05002601fc03c8015025603cc4f38375027a113450586350001) (ReplayFast.packedGroup 0 0x3800f13f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28480 : (runProg 6 (evenMask 217) (s28480,get4 s28480 0) p28480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h60 h63 h64 h68 h80 h88 h100 h103 h106 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7842 u64 64),(R u1 Z3 1)⟩,⟨Z986,(R Z4854 u8 8),Z986,Z986⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,⟨Z1186,(R Z5016 u100 100),Z1186,Z1186⟩,⟨Z1998,(R (R Z5976 u4 4) u68 68),Z1998,Z1998⟩,⟨(R u113 Z2928 113),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨Z2240,(R Z6354 u88 88),Z2240,Z2240⟩,⟨Z3328,(R Z7320 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z724,(R (R Z4706 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1494 93),Z5368,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6612,Z2435,Z2435⟩,⟨Z3615,(R Z7654 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,Z4910,Z1024,Z1024⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5709 u100 100) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z6826 u4 4) u68 68) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,(R (R Z4188 u63 63) u127 127),Z329,Z329⟩,⟨(R (R Z1227 u8 8) u56 56),Z5064,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6004 u4 4) u68 68),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2999,(R Z6979 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z548,(R (R Z4466 u63 63) u127 127),Z548,Z548⟩,⟨Z1414,(R Z5239 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4750 u8 8) u63 63) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1510 29),Z5458,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,(R (R Z7687 u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4044 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z4935,Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R (R Z5760 u63 63) u100 100) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2771 120),(R (R Z6844 u4 4) u68 68),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4246,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨(R u106 Z2183 106),(R Z6054 u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3062 60),Z7122,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z568,Z4547,Z568,Z568⟩,⟨Z1430,Z5279,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R Z6472 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,(R Z7565 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z908,(R Z4772 u8 8),Z908,Z908⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R (R Z6756 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3759,Z7739,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,Z4979,Z1139,Z1139⟩,⟨Z1962,(R Z5830 u103 103),Z1962,Z1962⟩,⟨(R u120 Z2869 120),(R (R Z6860 u4 4) u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z488,Z4294,Z488,Z488⟩,⟨Z1355,(R Z5155 u100 100),Z1355,Z1355⟩,⟨Z2214,Z6136,Z2214,Z2214⟩,⟨(R Z3182 u64 64),Z7209,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4604,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),(R Z5319 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6536,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3547,(R Z7629 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z954,(R Z4804 u8 8),Z954,Z954⟩,⟨(R (R Z1653 u80 80) u88 88),Z5593,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z6778 u4 4) u64 64) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3818,(R Z7781 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z991,Z991⟩,⟨(R u106 Z1756 106),(R Z5667 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2615 113),(R (R Z6813 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4142,Z293,Z293⟩,⟨(R Z1196 u88 88),(R Z5030 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,(R (R (R Z5982 u4 4) u68 68) u88 88),Z2032,Z2032⟩,⟨Z2946,(R (R (R Z6883 u4 4) u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z530,(R (R Z4368 u63 63) u127 127),Z530,Z530⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,⟨Z2249,Z6364,Z2249,Z2249⟩,⟨Z3339,Z7359,Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4731 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),Z5385,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2466,Z6624,Z2466,Z2466⟩,⟨Z3620,(R Z7661 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4915,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1820,(R Z5717 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2720 113),(R (R Z6830 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z4196,Z340,Z340⟩,⟨(R u29 Z1261 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2165 106),(R (R Z6012 u4 4) u68 68),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3041,Z7004,Z3041,Z3041⟩⟩,⟨⟨Z555,(R Z4476 u100 100),Z555,Z555⟩,⟨Z1418,(R Z5248 u100 100),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3462,(R Z7505 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4754 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R (R Z6726 u4 4) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,Z7710,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z4941,Z1108,Z1108⟩,⟨Z1940,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1940,Z1940⟩,⟨(R u120 Z2775 120),(R (R Z6848 u4 4) u68 68),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4251 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨(R u106 Z2187 106),Z6082,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7145,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4551 u63 63) u127 127),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1440,(R Z5287 u103 103),Z1440,Z1440⟩,⟨Z2329,(R Z6480 u88 88),Z2329,Z2329⟩,⟨Z3510,(R Z7576 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z923,(R (R Z4776 u8 8) u103 103),Z923,Z923⟩,⟨(R u93 Z1582 93),(R Z5542 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R Z6762 u4 4) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,Z7746,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z267,Z4098,Z267,Z267⟩,⟨(R Z1144 u88 88),Z4986,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R Z5856 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u120 Z2877 120),(R (R Z6864 u4 4) u68 68),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4314,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1359,(R Z5166 u103 103),Z1359,Z1359⟩,⟨Z2222,Z6152,Z2222,Z2222⟩,⟨Z3207,(R Z7233 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4619 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5328,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6543,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3572,(R Z7636 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z967,(R Z4815 u8 8),Z967,Z967⟩,⟨(R (R Z1657 u80 80) u88 88),Z5603,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z6796 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3850,(R Z7796 u64 64),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R (R Z4893 u8 8) u63 63) u127 127),Z998,Z998⟩,⟨Z1770,(R (R Z5679 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2628,(R (R (R Z6818 u4 4) u68 68) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z297,Z4156,Z297,Z297⟩,⟨Z1200,(R (R Z5050 u63 63) u127 127),Z1200,Z1200⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5988 u4 4) u68 68),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u106 Z2978 106),Z6950,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z539,Z4402,Z539,Z539⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z6380,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3385,Z7370,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z778 16),(R Z4736 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1502 29),Z5410,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2478,Z6656,Z2478,Z2478⟩,⟨Z3639,(R Z7668 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4019 u8 8) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z4922,Z1042,Z1042⟩,⟨Z1826,(R Z5727 u103 103),Z1826,Z1826⟩,⟨Z2744,(R (R Z6834 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R Z349 u103 103),Z4212,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),Z5083,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2174 106),(R (R Z6020 u4 4) u68 68),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3049 u124 124),Z7017,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4512 u63 63) u127 127),Z559,Z559⟩,⟨(R u60 Z1422 60),(R Z5260 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3470,Z7513,Z3470,Z3470⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4759 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R (R Z6737 u4 4) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3718,(R Z7722 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1117,Z4953,Z1117,Z1117⟩,⟨Z1947,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1947,Z1947⟩,⟨Z2803,(R (R Z6852 u4 4) u68 68),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R (R Z5137 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2197,Z6102,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7156,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z595,(R Z4570 u100 100),Z595,Z595⟩,⟨Z1447,(R (R Z5302 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u45 Z2337 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3531,Z7585,Z3531,Z3531⟩⟩,⟨⟨Z930,(R (R (R Z4783 u8 8) u63 63) u127 127),Z930,Z930⟩,⟨(R Z1604 u127 127),Z5554,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z6768 u4 4) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3773,(R Z7767 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z277,Z4114,Z277,Z277⟩,⟨Z1149,Z4997,Z1149,Z1149⟩,⟨Z1973,(R (R Z5956 u4 4) u68 68),Z1973,Z1973⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6869 u4 4) u68 68),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨Z1370,(R (R Z5182 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2229,(R Z6168 u64 64),Z2229,Z2229⟩,⟨(R u120 Z3305 120),(R Z7291 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),Z5335,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R Z7640 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z971,(R Z4827 u8 8),Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6800 u4 4) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3861,(R Z7807 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3988 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1007,Z4905,Z1007,Z1007⟩,⟨Z1789,(R (R Z5697 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u120 Z2661 120),(R (R (R Z6822 u4 4) u68 68) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z320,Z4182,Z320,Z320⟩,⟨Z1212,Z5059,Z1212,Z1212⟩,⟨(R u120 Z2076 120),(R (R Z5996 u4 4) u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2990,(R Z6971 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z544,Z4426,Z544,Z544⟩,⟨Z1410,(R Z5227 u103 103),Z1410,Z1410⟩,⟨(R u106 Z2272 106),Z6396,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3434,Z7395,Z3434,Z3434⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4741 u8 8) u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1506 29),Z5426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),(R Z6672 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3649,(R Z7679 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z4928,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5745,Z1835,Z1835⟩,⟨(R u120 Z2762 120),(R (R Z6840 u4 4) u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z383,(R Z4224 u103 103),Z383,Z383⟩,⟨Z1307,(R Z5094 u103 103),Z1307,Z1307⟩,⟨(R u106 Z2178 106),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3055 60),(R Z7067 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z563,Z4530,Z563,Z563⟩,⟨(R u60 Z1426 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R Z6456 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,Z7534,Z3493,Z3493⟩⟩,⟨⟨Z901,(R (R (R Z4767 u8 8) u63 63) u127 127),Z901,Z901⟩,⟨(R u29 Z1554 29),Z5516,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,(R Z7731 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z218,Z4070,Z218,Z218⟩,⟨Z1127,(R (R Z4965 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1951,(R (R Z5810 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u120 Z2820 120),(R (R Z6856 u4 4) u68 68),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z471,(R Z4276 u100 100),Z471,Z471⟩,⟨Z1348,Z5142,Z1348,Z1348⟩,⟨Z2209,(R Z6122 u88 88),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7169 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1456,Z5313,Z1456,Z1456⟩,⟨(R u109 Z2357 109),Z6524,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3540,Z7616,Z3540,Z3540⟩⟩,⟨⟨Z934,(R Z4788 u8 8),Z934,Z934⟩,⟨(R u16 Z1623 16),(R (R Z5576 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),(R (R Z6773 u4 4) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3811,(R Z7775 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z284,(R (R Z4120 u63 63) u127 127),Z284,Z284⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨Z1983,(R (R Z5964 u4 4) u68 68),Z1983,Z1983⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z6873 u4 4) u64 64) u68 68),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4336,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1381,Z5194,Z1381,Z1381⟩,⟨Z2236,Z6252,Z2236,Z2236⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),Z4702,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5352,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6584,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3595,(R Z7645 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z981,(R (R (R Z4848 u8 8) u63 63) u127 127),Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3868,(R Z7817 u64 64),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7851 u64 64),(R u1 Z18 1)⟩,⟨Z988,(R Z4857 u8 8),Z988,Z988⟩,⟨(R Z1736 u42 42),(R (R Z5662 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2612 113),(R (R Z6810 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,⟨Z1190,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1190,Z1190⟩,⟨Z1999,(R (R Z5978 u4 4) u68 68),Z1999,Z1999⟩,⟨(R u113 Z2933 113),(R (R (R Z6880 u4 4) u64 64) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,Z4362,Z518,Z518⟩,⟨Z1388,(R (R Z5207 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2242,(R Z6355 u88 88),Z2242,Z2242⟩,⟨Z3333,(R Z7332 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4707 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1495 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2442 16),Z6616,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3616,(R Z7655 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,(R Z3998 u8 8),Z35,Z35⟩,⟨Z1030,(R Z4911 u100 100),Z1030,Z1030⟩,⟨(R Z1815 u100 100),(R Z5711 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2713 113),(R (R (R Z6827 u4 4) u68 68) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z4190,Z331,Z331⟩,⟨Z1254,(R Z5065 u103 103),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6006 u4 4) u68 68),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3009 60),(R Z6980 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,(R (R Z4467 u63 63) u127 127),Z550,Z550⟩,⟨Z1415,Z5241,Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z6424,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,(R Z7500 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z796 16),(R Z4751 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3677,Z7700,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,(R (R Z4936 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1924,(R (R Z5762 u100 100) u103 103),Z1924,Z1924⟩,⟨(R u120 Z2772 120),(R (R Z6845 u4 4) u68 68),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4247,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1328,(R (R Z5114 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u106 Z2184 106),Z6062,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3066 60),Z7126,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z569,Z4548,Z569,Z569⟩,⟨(R u60 Z1431 60),Z5280,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2325 109),(R Z6474 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3503,(R Z7566 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z920,(R Z4773 u8 8),Z920,Z920⟩,⟨(R u29 Z1567 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z6757 u4 4) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3760,(R Z7740 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨Z1963,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1963,Z1963⟩,⟨(R u120 Z2871 120),(R (R Z6861 u4 4) u68 68),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4306,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1356,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1356,Z1356⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨Z3183,Z7210,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4615,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),Z5321,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6538,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3551,(R Z7631 u64 64),Z3551,Z3551⟩⟩,⟨⟨Z959,(R (R Z4805 u8 8) u103 103),Z959,Z959⟩,⟨(R Z1654 u88 88),(R (R Z5597 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6793 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3823,Z7785,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R (R Z4875 u8 8) u63 63) u127 127),Z993,Z993⟩,⟨(R u106 Z1758 106),(R Z5670 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2616 113),(R (R Z6815 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z4146,Z294,Z294⟩,⟨(R Z1197 u88 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2035,(R (R (R Z5983 u4 4) u68 68) u88 88),Z2035,Z2035⟩,⟨(R u60 Z2950 60),Z6912,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z6366,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3361,Z7360,Z3361,Z3361⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4732 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5392 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,Z6632,Z2467,Z2467⟩,⟨Z3632,(R Z7662 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u68 68),Z4916,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨Z2731,(R (R Z6831 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨Z343,Z4202,Z343,Z343⟩,⟨(R u93 Z1281 93),Z5073,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2166 106),(R (R Z6014 u4 4) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7008 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4494,Z556,Z556⟩,⟨Z1419,(R (R Z5257 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,(R Z7506 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4755 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6730 u4 4) u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3689,(R Z7711 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R Z4942 u100 100),Z1111,Z1111⟩,⟨Z1943,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R (R Z6849 u4 4) u68 68),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4252 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R (R Z5126 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u106 Z2188 106),Z6084,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3076 60),Z7150,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4552 u63 63) u127 127),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1442,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R Z6484 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,(R (R Z7577 u64 64) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z926,(R Z4778 u8 8),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z6765 u4 4) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3764,(R Z7747 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4100,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1145 u88 88),Z4989,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R (R Z5862 u63 63) u127 127),Z1970,Z1970⟩,⟨(R u120 Z2878 120),(R (R Z6865 u4 4) u68 68),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z496,Z4316,Z496,Z496⟩,⟨Z1360,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1360,Z1360⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨Z3208,Z7239,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4620 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5330 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6544,Z2382,Z2382⟩,⟨Z3574,(R Z7637 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z968,(R (R Z4818 u8 8) u103 103),Z968,Z968⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5607 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z6797 u4 4) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3854,Z7801,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3983 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1000,Z1000⟩,⟨Z1771,(R Z5682 u103 103),Z1771,Z1771⟩,⟨(R u60 Z2643 60),(R (R (R Z6819 u4 4) u68 68) u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z298,(R Z4160 u103 103),Z298,Z298⟩,⟨Z1202,(R (R Z5056 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u120 Z2070 120),(R (R Z5990 u4 4) u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨Z541,(R (R Z4418 u63 63) u127 127),Z541,Z541⟩,⟨Z1407,Z5220,Z1407,Z1407⟩,⟨(R u60 Z2261 60),Z6382,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3417,Z7375,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z780 16),(R Z4737 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1503 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2482,Z6660,Z2482,Z2482⟩,⟨Z3641,(R Z7671 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4020 u8 8) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1829,Z1829⟩,⟨Z2753,(R (R Z6837 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z350 u103 103),Z4219,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5087 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2175 106),(R (R Z6022 u4 4) u68 68),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7026 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R Z4516 u100 100),Z560,Z560⟩,⟨(R u60 Z1423 60),Z5262,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),(R Z6448 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,Z7516,Z3488,Z3488⟩⟩,⟨⟨Z883,(R (R Z4760 u8 8) u103 103),Z883,Z883⟩,⟨(R u93 Z1535 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R (R Z6742 u4 4) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3719,Z7724,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,(R Z4958 u103 103),Z1119,Z1119⟩,⟨Z1948,Z5802,Z1948,Z1948⟩,⟨Z2806,(R (R Z6853 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z455,Z4262,Z455,Z455⟩,⟨Z1345,(R Z5138 u100 100),Z1345,Z1345⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7157 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z601,(R Z4572 u100 100),Z601,Z601⟩,⟨Z1450,Z5305,Z1450,Z1450⟩,⟨(R u45 Z2338 45),Z6496,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3533,(R Z7587 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z931,(R Z4784 u8 8),Z931,Z931⟩,⟨Z1606,(R Z5561 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z6769 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3774,Z7769,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z281,Z4116,Z281,Z281⟩,⟨Z1154,(R (R Z5001 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1974,(R (R Z5958 u4 4) u68 68),Z1974,Z1974⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6870 u4 4) u68 68),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4328,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,(R (R Z5186 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2230,(R Z6188 u88 88),Z2230,Z2230⟩,⟨Z3306,(R Z7292 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z696,(R (R (R Z4648 u63 63) u103 103) u127 127),Z696,Z696⟩,⟨(R u93 Z1487 93),Z5341,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),Z6560,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3591,(R Z7641 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z972,(R (R (R Z4837 u8 8) u63 63) u127 127),Z972,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5624 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6801 u4 4) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3863,(R Z7811 u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3990 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u4 4),Z4906,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1811,(R (R Z5701 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u120 Z2667 120),(R (R (R Z6823 u4 4) u68 68) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4184,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1223 u56 56),Z5060,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5998 u4 4) u68 68),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u106 Z2991 106),(R Z6973 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z545,Z4427,Z545,Z545⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨Z2275,(R Z6402 u88 88),Z2275,Z2275⟩,⟨Z3439,(R Z7397 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z787 16),(R Z4742 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1507 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2486 u80 80),Z6676,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3651,(R Z7683 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4031 u8 8),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1082 93),(R Z4929 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R (R Z5746 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2763 120),(R (R Z6841 u4 4) u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4234,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1315,Z5096,Z1315,Z1315⟩,⟨(R u106 Z2179 106),Z6030,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3056 60),(R Z7106 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z564,Z4534,Z564,Z564⟩,⟨Z1427,(R Z5271 u100 100),Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R Z6460 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,Z7536,Z3495,Z3495⟩⟩,⟨⟨Z904,(R Z4768 u8 8),Z904,Z904⟩,⟨(R u29 Z1555 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z6753 u4 4) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3739,(R Z7732 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨Z1954,(R (R Z5816 u63 63) u127 127),Z1954,Z1954⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6857 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z476,Z4278,Z476,Z476⟩,⟨Z1349,Z5143,Z1349,Z1349⟩,⟨Z2210,(R Z6124 u88 88),Z2210,Z2210⟩,⟨Z3158,Z7202,Z3158,Z3158⟩⟩,⟨⟨(R Z615 u68 68),(R Z4590 u103 103),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1460,Z5314,Z1460,Z1460⟩,⟨(R u109 Z2358 109),Z6527,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3542,Z7621,Z3542,Z3542⟩⟩,⟨⟨Z936,(R (R (R Z4798 u8 8) u63 63) u127 127),Z936,Z936⟩,⟨(R Z1628 u64 64),(R (R Z5580 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6774 u4 4) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3813,Z7776,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,⟨Z1169,Z5007,Z1169,Z1169⟩,⟨Z1984,(R (R Z5966 u4 4) u68 68),Z1984,Z1984⟩,⟨Z2893,(R (R Z6874 u4 4) u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z504 106),(R Z4340 u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1382,Z5195,Z1382,Z1382⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨Z3318,Z7315,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),Z4703,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5353 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6588,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R Z7646 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z983,(R (R Z4849 u8 8) u100 100),Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z6806 u4 4) u68 68) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3873,Z7821,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7852 u64 64),(R u65 Z19 65)⟩,⟨Z989,(R (R (R Z4858 u8 8) u63 63) u127 127),Z989,Z989⟩,⟨(R Z1737 u42 42),(R Z5663 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2613 113),(R (R Z6811 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,⟨Z1193,Z5027,Z1193,Z1193⟩,⟨Z2030,(R (R Z5980 u4 4) u68 68),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R (R Z6881 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z519,(R (R Z4366 u63 63) u127 127),Z519,Z519⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨Z2247,(R Z6356 u88 88),Z2247,Z2247⟩,⟨Z3335,(R Z7341 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z750,(R (R Z4708 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1496 93),(R Z5377 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2453 16),Z6620,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3618,(R (R Z7659 u64 64) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4000 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4912,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1817 u103 103),(R Z5712 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,Z4194,Z332,Z332⟩,⟨(R u29 Z1255 29),Z5067,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z6008 u4 4) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3019,Z6987,Z3019,Z3019⟩⟩,⟨⟨Z551,(R (R Z4468 u63 63) u127 127),Z551,Z551⟩,⟨Z1416,Z5242,Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6426,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3458,(R Z7501 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4752 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,Z7702,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,Z4939,Z1102,Z1102⟩,⟨Z1936,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1936,Z1936⟩,⟨(R u120 Z2773 120),(R (R Z6846 u4 4) u68 68),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4248,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1329,(R Z5117 u100 100),Z1329,Z1329⟩,⟨(R u106 Z2185 106),Z6070,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3067 60),Z7137,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4549 u63 63) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1432 60),(R (R Z5284 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),(R Z6476 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R Z7567 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z921,(R (R Z4774 u8 8) u100 100),Z921,Z921⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R (R Z6758 u4 4) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3761,Z7741,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z244,Z4088,Z244,Z244⟩,⟨(R Z1142 u88 88),Z4982,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1966,Z1966⟩,⟨(R u120 Z2872 120),(R (R (R Z6862 u4 4) u64 64) u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z491,Z4308,Z491,Z491⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨Z2219,Z6148,Z2219,Z2219⟩,⟨Z3195,Z7212,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4616,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1465 u124 124),Z5322,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2363 109),Z6540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3564,(R Z7632 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z960,(R Z4808 u8 8),Z960,Z960⟩,⟨(R Z1655 u80 80),Z5599,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2574,Z2574⟩,⟨Z3825,(R Z7786 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R (R Z4878 u8 8) u103 103),Z994,Z994⟩,⟨(R Z1761 u100 100),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z6816 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,Z4148,Z295,Z295⟩,⟨(R Z1198 u88 88),Z5042,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R (R (R Z5984 u4 4) u68 68) u88 88),Z2041,Z2041⟩,⟨(R u60 Z2959 60),(R Z6916 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z532,Z4378,Z532,Z532⟩,⟨Z1395,(R Z5214 u103 103),Z1395,Z1395⟩,⟨Z2251,Z6368,Z2251,Z2251⟩,⟨Z3363,Z7362,Z3363,Z3363⟩⟩,⟨⟨(R Z774 u80 80),(R Z4733 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1500,Z1500⟩,⟨Z2472,Z6640,Z2472,Z2472⟩,⟨Z3633,(R (R Z7666 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4012 u8 8) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z4920 u63 63) u127 127),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1823,Z5723,Z1823,Z1823⟩,⟨Z2734,(R (R Z6832 u4 4) u68 68),Z2734,Z2734⟩⟩,⟨⟨Z347,Z4210,Z347,Z347⟩,⟨(R u93 Z1286 93),Z5074,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2170 106),(R (R Z6016 u4 4) u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7009,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4510 u63 63) u127 127),Z557,Z557⟩,⟨(R u60 Z1420 60),(R Z5258 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R Z7509 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4757 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3691,Z7716,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z4947,Z1114,Z1114⟩,⟨Z1945,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1945,Z1945⟩,⟨Z2785,(R (R Z6850 u4 4) u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R Z5128 u100 100),Z1336,Z1336⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R (R u60 Z3077 60) u64 64),Z7152,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4556 u100 100),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1444,Z5298,Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R Z6487 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,Z7579,Z3528,Z3528⟩⟩,⟨⟨Z927,(R Z4779 u8 8),Z927,Z927⟩,⟨(R u93 Z1591 93),(R Z5545 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R Z6766 u4 4) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3765,Z7757,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z275,Z4102,Z275,Z275⟩,⟨(R Z1147 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,(R (R Z5868 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u120 Z2880 120),(R (R Z6867 u4 4) u68 68),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨Z1368,Z5178,Z1368,Z1368⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨Z3209,Z7284,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5332 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3575,(R Z7638 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z969,(R Z4821 u8 8),Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5612 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6798 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3858,(R Z7802 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1002,Z1002⟩,⟨Z1772,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1772,Z1772⟩,⟨(R u60 Z2648 60),(R (R (R Z6820 u4 4) u68 68) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z299,Z4170,Z299,Z299⟩,⟨Z1203,Z5057,Z1203,Z1203⟩,⟨Z2071,(R (R Z5992 u4 4) u68 68),Z2071,Z2071⟩,⟨(R u106 Z2982 106),Z6954,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z542,(R (R Z4419 u63 63) u127 127),Z542,Z542⟩,⟨Z1408,(R (R Z5221 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 Z2262 60),Z6384,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3427,(R Z7382 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z781 16),(R Z4739 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1504 29),(R (R Z5417 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2483 u80 80),Z6664,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3642,(R (R Z7672 u64 64) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4926,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨Z2754,(R (R (R Z6838 u4 4) u64 64) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u103 103),Z4220,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1299 93),Z5091,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2176 106),(R (R Z6024 u4 4) u68 68),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3051 u127 127),(R Z7030 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z561,Z4519,Z561,Z561⟩,⟨Z1424,Z5263,Z1424,Z1424⟩,⟨(R u109 Z2318 109),(R Z6450 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,Z7517,Z3489,Z3489⟩⟩,⟨⟨Z894,(R Z4763 u8 8),Z894,Z894⟩,⟨(R u93 Z1536 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),(R (R Z6743 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3721,(R Z7726 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4062,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨Z1949,(R (R Z5806 u63 63) u127 127),Z1949,Z1949⟩,⟨(R Z2810 u56 56),(R (R Z6854 u4 4) u68 68),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨Z1346,Z5139,Z1346,Z1346⟩,⟨Z2199,Z6116,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7161,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z607,(R Z4584 u100 100),Z607,Z607⟩,⟨Z1451,(R (R Z5306 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2339 45),Z6504,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3536,Z7606,Z3536,Z3536⟩⟩,⟨⟨Z932,(R Z4785 u8 8),Z932,Z932⟩,⟨(R u16 Z1614 16),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2551 113),(R (R Z6770 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3793,Z7770,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z282,(R (R Z4118 u63 63) u127 127),Z282,Z282⟩,⟨Z1155,(R Z5002 u100 100),Z1155,Z1155⟩,⟨Z1975,(R (R Z5960 u4 4) u68 68),Z1975,Z1975⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6871 u4 4) u68 68),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4332 u100 100),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1378,(R (R Z5192 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R u120 Z3310 120),Z7307,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z714,(R (R Z4691 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3593,(R (R Z7642 u64 64) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z979,(R Z4838 u8 8),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6803 u4 4) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3864,Z7813,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3991 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4908,Z1017,Z1017⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5707 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R Z6824 u4 4) u68 68) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4186 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5062,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2083,(R (R Z6000 u4 4) u68 68),Z2083,Z2083⟩,⟨(R u106 Z2992 106),(R Z6974 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z546,Z4434,Z546,Z546⟩,⟨Z1412,(R (R Z5234 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u106 Z2281 106),(R Z6404 u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3451,(R Z7489 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z789 16),(R Z4746 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1508 29),Z5449,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2487 u80 80),Z6680,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3671,(R (R Z7684 u64 64) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,(R Z4042 u8 8),Z88,Z88⟩,⟨(R u93 Z1083 93),Z4931,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5752 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),(R (R Z6842 u4 4) u68 68),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4235,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨(R u106 Z2180 106),Z6046,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3060 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u60 Z1428 60),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),(R Z6464 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,Z7547,Z3496,Z3496⟩⟩,⟨⟨Z906,(R Z4769 u8 8),Z906,Z906⟩,⟨(R u29 Z1556 29),(R Z5522 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R Z6754 u4 4) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3756,Z7733,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z4974,Z1131,Z1131⟩,⟨Z1957,(R Z5823 u103 103),Z1957,Z1957⟩,⟨(R u120 Z2867 120),(R (R Z6858 u4 4) u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z483 u42 42),Z4280,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1353,(R (R Z5147 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2211,Z6130,Z2211,Z2211⟩,⟨(R Z3180 u64 64),(R Z7203 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4592 u103 103),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1461 u124 124),Z5316,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2359 109),Z6528,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3545,(R Z7622 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z941,(R Z4799 u8 8),Z941,Z941⟩,⟨Z1639,(R (R Z5586 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R (R Z6776 u4 4) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3816,Z7778,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z286,Z4124,Z286,Z286⟩,⟨Z1170,(R (R Z5011 u63 63) u127 127),Z1170,Z1170⟩,⟨Z1987,(R (R Z5968 u4 4) u68 68),Z1987,Z1987⟩,⟨(R u49 Z2895 49),(R (R Z6875 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4350,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1383,Z5197,Z1383,Z1383⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨Z3325,Z7317,Z3325,Z3325⟩⟩,⟨⟨(R Z721 u80 80),Z4704,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z5358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6604,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,(R Z7652 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z984,(R Z4850 u8 8),Z984,Z984⟩,⟨Z1712,(R (R Z5646 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z6807 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3874,Z7828,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R (R Z4860 u8 8) u100 100) u103 103),Z990,Z990⟩,⟨(R u106 Z1755 106),(R Z5666 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2614 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z4138,Z291,Z291⟩,⟨(R Z1195 u88 88),(R (R Z5028 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2031,(R (R (R Z5981 u4 4) u68 68) u88 88),Z2031,Z2031⟩,⟨Z2942,(R (R (R Z6882 u4 4) u64 64) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z522,(R (R Z4367 u63 63) u127 127),Z522,Z522⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R u60 Z2248 60),Z6358,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3337,Z7351,Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4730 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),Z6623,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3619,(R Z7660 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4006 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R Z4913 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1819,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R (R Z6829 u4 4) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨(R u29 Z1260 29),Z5068,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2164 106),(R (R Z6010 u4 4) u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3025 u63 63),(R Z7000 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨(R u60 Z1417 60),(R (R Z5246 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2307 45),Z6428,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3460,(R Z7503 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5464 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R Z6711 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,Z7703,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨Z1937,(R Z5774 u100 100),Z1937,Z1937⟩,⟨(R u120 Z2774 120),(R (R (R Z6847 u4 4) u64 64) u68 68),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4250 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5119 u103 103),Z1330,Z1330⟩,⟨(R u106 Z2186 106),Z6080,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3072 60),Z7138,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4550 u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1433 60),(R Z5286 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2328 109),(R Z6478 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3506,(R Z7570 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z922,(R Z4775 u8 8),Z922,Z922⟩,⟨(R u93 Z1581 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z6759 u4 4) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,Z7743,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,(R Z4092 u103 103),Z247,Z247⟩,⟨(R Z1143 u88 88),(R Z4983 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u120 Z2874 120),(R (R Z6863 u4 4) u68 68),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4310 u63 63) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1358,(R (R Z5164 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2220,Z6149,Z2220,Z2220⟩,⟨Z3206,(R Z7227 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4618 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z6541,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3566,(R Z7634 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z962,(R (R (R Z4812 u8 8) u63 63) u127 127),Z962,Z962⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,(R (R Z6795 u4 4) u68 68),Z2575,Z2575⟩,⟨Z3830,(R Z7795 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z996,Z996⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨Z2626,(R (R (R Z6817 u4 4) u64 64) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z296,(R Z4152 u100 100),Z296,Z296⟩,⟨(R Z1199 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5986 u4 4) u68 68),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u60 Z2961 60),Z6948,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z536,(R Z4392 u103 103),Z536,Z536⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨(R u60 Z2252 60),Z6376,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3375,Z7368,Z3375,Z3375⟩⟩,⟨⟨Z776,(R Z4734 u8 8),Z776,Z776⟩,⟨(R u29 Z1501 29),Z5403,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2473,Z6644,Z2473,Z2473⟩,⟨Z3635,(R Z7667 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4015 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4921,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1824,(R (R Z5724 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2743,(R (R Z6833 u4 4) u68 68),Z2743,Z2743⟩⟩,⟨⟨(R Z348 u103 103),Z4211,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z5077,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2171 106),(R (R Z6018 u4 4) u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7011,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R (R Z4511 u63 63) u127 127),Z558,Z558⟩,⟨Z1421,Z5259,Z1421,Z1421⟩,⟨(R u109 Z2315 109),Z6440,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R (R Z7511 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4758 u8 8) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5483 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6736 u4 4) u68 68) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3716,(R Z7717 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1116,(R (R Z4951 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1946,(R Z5791 u103 103),Z1946,Z1946⟩,⟨Z2787,(R (R Z6851 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R Z5130 u103 103),Z1337,Z1337⟩,⟨Z2193,(R Z6100 u64 64),Z2193,Z2193⟩,⟨(R (R u60 Z3078 60) u64 64),Z7154,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4560 u100 100) u103 103),Z594,Z594⟩,⟨Z1445,Z5301,Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R Z6488 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,Z7583,Z3530,Z3530⟩⟩,⟨⟨Z929,(R Z4782 u8 8),Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z6767 u4 4) u68 68) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3769,(R Z7758 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z276,Z4104,Z276,Z276⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨Z1972,(R (R Z5954 u4 4) u68 68),Z1972,Z1972⟩,⟨(R u120 Z2883 120),(R (R (R Z6868 u4 4) u64 64) u68 68),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u106 Z498 106),Z4322,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1369,Z5181,Z1369,Z1369⟩,⟨Z2225,(R Z6165 u64 64),Z2225,Z2225⟩,⟨(R u120 Z3304 120),(R Z7286 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z671,(R Z4644 u103 103),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5334,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),Z6552,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3578,(R Z7639 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z970,(R (R (R Z4825 u8 8) u63 63) u127 127),Z970,Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6799 u4 4) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3860,Z7806,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3986 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z4904,Z1004,Z1004⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R Z2651 u56 56),(R (R (R Z6821 u4 4) u68 68) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨Z1206,Z5058,Z1206,Z1206⟩,⟨(R u120 Z2072 120),(R (R Z5994 u4 4) u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u106 Z2989 106),Z6956,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z543,Z4422,Z543,Z543⟩,⟨Z1409,Z5224,Z1409,Z1409⟩,⟨(R u106 Z2269 106),Z6388,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3432,(R Z7387 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u16 Z783 16),(R Z4740 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1505 29),Z5425,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),Z6668,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3645,(R (R Z7677 u64 64) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4927 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5742 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2757 u56 56),(R (R Z6839 u4 4) u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4223 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,Z5093,Z1304,Z1304⟩,⟨(R u106 Z2177 106),(R (R (R Z6026 u4 4) u64 64) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3054 60),(R Z7041 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z562,Z4520,Z562,Z562⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R Z6454 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,Z7533,Z3491,Z3491⟩⟩,⟨⟨Z900,(R Z4766 u8 8),Z900,Z900⟩,⟨Z1553,(R (R Z5508 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R (R Z6746 u4 4) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,Z7727,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4064,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z4961,Z1121,Z1121⟩,⟨Z1950,Z5809,Z1950,Z1950⟩,⟨(R u120 Z2817 120),(R (R (R Z6855 u4 4) u64 64) u68 68),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z465,Z4270,Z465,Z465⟩,⟨Z1347,(R Z5140 u103 103),Z1347,Z1347⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7168,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1453,(R (R Z5312 u63 63) u127 127),Z1453,Z1453⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6508,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3538,Z7610,Z3538,Z3538⟩⟩,⟨⟨Z933,(R Z4787 u8 8),Z933,Z933⟩,⟨(R u16 Z1620 16),Z5572,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2552 113),(R (R Z6771 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3794,Z7774,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z283,(R (R Z4119 u63 63) u127 127),Z283,Z283⟩,⟨Z1158,(R Z5004 u103 103),Z1158,Z1158⟩,⟨Z1976,(R (R Z5962 u4 4) u68 68),Z1976,Z1976⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6872 u4 4) u68 68),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z502,Z4334,Z502,Z502⟩,⟨Z1380,Z5193,Z1380,Z1380⟩,⟨Z2233,Z6220,Z2233,Z2233⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7308 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4692 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6572,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3594,(R Z7643 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z980,(R (R Z4839 u8 8) u100 100),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6804 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3866,(R Z7816 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3992 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4909,Z1019,Z1019⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5708 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z6825 u4 4) u68 68) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R (R Z4187 u63 63) u127 127),Z328,Z328⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5063 u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6002 u4 4) u68 68),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2994 u124 124),(R Z6975 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z547,Z4450,Z547,Z547⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R (R Z2293 u100 100) u124 124),Z6408,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z790 16),(R Z4749 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1509 29),Z5455,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6688 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R (R Z7686 u64 64) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4043 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z4932,Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R Z5753 u100 100) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R (R Z6843 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4236,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1322,(R (R Z5101 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u106 Z2182 106),Z6050,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3061 60),Z7121,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4546,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1429 60),(R Z5277 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),(R Z6468 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R Z7556 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z907,(R Z4770 u8 8),Z907,Z907⟩,⟨(R u29 Z1564 29),(R Z5524 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R (R Z6755 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3758,Z7738,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4080,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,(R (R Z4978 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1960,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1960,Z1960⟩,⟨(R u120 Z2868 120),(R (R Z6859 u4 4) u68 68),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z486,(R Z4282 u103 103),Z486,Z486⟩,⟨Z1354,(R Z5152 u100 100),Z1354,Z1354⟩,⟨Z2213,Z6132,Z2213,Z2213⟩,⟨(R Z3181 u64 64),Z7204,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4603,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1462 u124 124),(R Z5317 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6532 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3546,Z7628,Z3546,Z3546⟩⟩,⟨⟨Z942,(R Z4802 u8 8),Z942,Z942⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R (R Z6777 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3817,Z7780,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,⟨Z1172,(R Z5015 u100 100),Z1172,Z1172⟩,⟨Z1996,(R (R Z5974 u4 4) u68 68),Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R (R Z6876 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,Z4351,Z506,Z506⟩,⟨Z1384,(R Z5200 u103 103),Z1384,Z1384⟩,⟨Z2239,Z6352,Z2239,Z2239⟩,⟨Z3327,Z7318,Z3327,Z3327⟩⟩,⟨⟨Z722,(R (R Z4705 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6608,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3614,(R Z7653 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z985,(R (R Z4851 u8 8) u103 103),Z985,Z985⟩,⟨(R Z1733 u42 42),(R (R Z5652 u63 63) u127 127),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2604 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3875,(R Z7841 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28480 ok28480)
