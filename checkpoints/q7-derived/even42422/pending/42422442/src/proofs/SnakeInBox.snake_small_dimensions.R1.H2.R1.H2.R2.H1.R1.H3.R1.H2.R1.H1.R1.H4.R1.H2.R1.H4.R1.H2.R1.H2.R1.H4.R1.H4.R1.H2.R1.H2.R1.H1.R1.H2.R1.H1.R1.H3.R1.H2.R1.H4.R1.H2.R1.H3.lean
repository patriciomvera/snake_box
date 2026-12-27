import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s37134 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 9076473701182937939980) (lf 77978150488493595035746308)) (node (lf 6509764625) (lf 105558351306816) (lf 140749836845104) (lf 6509764625)) (node (lf 2056371) (lf 7822338308443889827870) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 828747553117241358) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3285391) (lf 7969885230639977381902) (lf 1006739467)) (node (lf 15772016811) (lf 684626315713904656) (lf 9002983994349209714758) (lf 15772016811)) (node (lf 11953940565911115702338) (lf 7896017207143898185774) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040960235) (lf 828753601303609382) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956877) (lf 1134996725959720976) (lf 9076897043945958047764) (lf 9731956877)) (node (lf 62125695672337) (lf 9298077826646756917264) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1135006070466281524) (lf 5839167571) (lf 5839167571)) (node (lf 64329148440629) (lf 1130538759688732742) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026205551489900678) (lf 878297596391964716) (lf 8560181053094384680996) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 9298023787849274884120) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 123152819290190) (lf 6510288921) (lf 6510288921)) (node (lf 210014640521278) (lf 6125057697579801018376) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1044912086343614476) (lf 1089541)) (node (lf 810742502000967812) (lf 963882483530252364) (lf 1062977062656868400) (lf 810742502000967812)) (node (lf 12953559221) (lf 9298122870339612098590) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 1044920335634071572) (lf 1892547) (lf 1892547))) (node (node (lf 5167751181) (lf 3391869) (lf 7231799298206673846292) (lf 5167751181)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 9076897081329353392216) (lf 130303739125925)) (node (lf 1630405) (lf 7822338317239982850094) (lf 1630405) (lf 1630405)) (node (lf 68726792233005) (lf 101165472088112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3556974613) (lf 918841536568459288) (lf 140747555078166) (lf 3556974613)) (node (lf 16308953267) (lf 6346391613663047041048) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 100063074959414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 1099005862830047336) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5973155865) (lf 1135001675037114412) (lf 9076897052742051069988) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 9298122867041077215256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 1130484879457419272) (lf 778323) (lf 778323)) (node (lf 3326211) (lf 9076545756577952743432) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 8560262104693537964044) (lf 13221798021)) (node (lf 1035923583015338118) (lf 138546787237955) (lf 8781532985775163473976) (lf 1035923583015338118)) (node (lf 516127) (lf 8264952087519248678956) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 882790749182656534) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 9002758786880050085908) (lf 43433863553039)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 1153056760912593012) (lf 25841409253391)) (node (lf 5302231115) (lf 1135002771931398190) (lf 5302231115) (lf 5302231115)) (node (lf 7449960495) (lf 17181138992) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087250813074) (lf 878296495940796446) (lf 9076870023447705403414) (lf 954862087250813074)) (node (lf 101716973740181) (lf 7895981166252251250712) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9298077853035035983936) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 5239505895649074839560) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850651272) (lf 1135002774548742190) (lf 9076626837863919976486) (lf 972878684850651272)) (node (lf 466997) (lf 6715398556030482104350) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 1130522262853320712) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8781623031379431981064) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 6789140487533087719438) (lf 13355835527)) (node (lf 3825508361) (lf 123158389456992) (lf 8781713129760258621496) (lf 3825508361)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1130504672546062372) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 89619861979152) (lf 7305793440084505690132) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 7896026197850478526480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 8265060178308352278580) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662171696) (lf 1130522266879852612) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87421443301511) (lf 86866653634590) (lf 1044925280483147812) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7896017195049270280216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 963882476215320652) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037532) (lf 8559928836122088685576) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 253977) (lf 100066497511478) (lf 9076861025044543668262) (lf 253977)) (node (lf 499755) (lf 9297969747952281223198) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 85221546786828) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 6789041407241773760524) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 6789140486433576091660) (lf 1335429)) (node (lf 319523) (lf 963877535526600768) (lf 140750642249776) (lf 319523)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 1130534357884059662) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3482023) (lf 9002983963562884136974) (lf 11476787339)) (node (lf 59926403964941) (lf 6641539514444890226704) (lf 9076843028238220197958) (lf 59926403964941)) (node (lf 14295867589) (lf 819750794927980590) (lf 14295867589) (lf 14295867589)) (node (lf 15772246187) (lf 1130512369261789222) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 711652308504789016) (lf 6789140491931134230550) (lf 1543675923)) (node (lf 62126769446929) (lf 79172354031632) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309199059) (lf 7896071254737473241142) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 1062968269717995608) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 8707836070477622345764) (lf 13745439023113)) (node (lf 135802102669479) (lf 8265060162915189489688) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 9298122900026426048596) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042656) (lf 8560027915313891016712) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1107962482066325516) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 112163273179212) (lf 140753058463792) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 1071941933398343700) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3506557) (lf 6125057704176870785044) (lf 95117487743109)) (node (lf 846771849111306380) (lf 7822194185559232315408) (lf 9076861061328427384936) (lf 846771849111306380)) (node (lf 15638143175) (lf 963865983540903982) (lf 15638143175) (lf 15638143175)) (node (lf 130307497500845) (lf 138001997414448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704425477) (lf 954870333587488792) (lf 8781478923887937257494) (lf 5704425477)) (node (lf 29140480991253) (lf 7526983234382605828120) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 954863184077553718) (lf 119311307530389) (lf 119311307530389)) (node (lf 974903) (lf 140754334580840) (lf 974903) (lf 974903))) (node (node (lf 119307280507029) (lf 864786796906020910) (lf 972868784883105830) (lf 119307280507029)) (node (lf 31339772813337) (lf 6420241643651337650206) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 1130493675550572552) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 1044909887320358920) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1153040261258608652) (lf 2617319431)) (node (lf 3825524773) (lf 1008922877850550356) (lf 9002902921859335503928) (lf 3825524773)) (node (lf 12819292335) (lf 7527091331768779194412) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 878296495001272336) (lf 972858889278455828) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 7084360451406527102992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 1130512370469748792) (lf 16040935654) (lf 16040935654))) (node (node (lf 1237015) (lf 810737553727979550) (lf 6789149506826970382372) (lf 1237015)) (node (lf 103916265447589) (lf 6715398552731947221016) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 105560633098304) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 7969624018563054534664) (lf 7852597337) (lf 7852597337))) (node (node (lf 172045) (lf 954862087988478004) (lf 8560181054193896308774) (lf 172045)) (node (lf 466969) (lf 7895990176750040891422) (lf 466969) (lf 466969)) (node (lf 794717) (lf 1130533257969762312) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 9003056017858387312648) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 1153012773601722382) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 138551552344176) (lf 9003083065844430651448) (lf 7046897713)) (node (lf 1597507) (lf 1008900880974069804) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 972867689868099620) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 954870333050617872) (lf 9076680871163843870740) (lf 1187857)) (node (lf 62125695688749) (lf 7527136352371890192400) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028197523471) (lf 1008905279020580916) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 954870333990141982) (lf 1107975676205858852) (lf 118207768879239)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 8265105227498765598796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088509751603462204) (lf 9076437670186895654920) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2080579601) (lf 963870381587324982) (lf 1153052357631524902) (lf 2080579601)) (node (lf 1414164371881738282) (lf 7896026205547059920926) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794719) (lf 972862741059141644) (lf 794719) (lf 794719)) (node (lf 3506477) (lf 8707502790911056789516) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 9002749775282748817420) (lf 1335431)) (node (lf 1400995) (lf 105564055928896) (lf 1107994367903711280) (lf 1400995)) (node (lf 532541) (lf 86868935426078) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 747682760227078164) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3375481) (lf 9076842997451894620174) (lf 1155085)) (node (lf 59926403915789) (lf 711647911196475408) (lf 9076843038133824847960) (lf 59926403915789)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 1130531060959739942) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161191059) (lf 783715955561054232) (lf 1153011674626949142) (lf 14161191059)) (node (lf 3557187603) (lf 954842293356625936) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 918834384776822838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 1108004265991782488) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972893719) (lf 94568939372588) (lf 9003056033251550101540) (lf 5972893719)) (node (lf 135802505322663) (lf 963853888912998424) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1008923971792142422) (lf 15101272277) (lf 15101272277)) (node (lf 17248813248) (lf 1153011673687425032) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 6912663591) (lf 117653516173379) (lf 140753326932016) (lf 6912663591)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 140747891441684) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3408255) (lf 8560027921910960783380) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9297933711458680799248) (lf 9076897090125446414440) (lf 8707709974640019669132)) (node (lf 1613961) (lf 7896161322331974303790) (lf 1613961) (lf 1613961)) (node (lf 1067481769849749676) (lf 138004279394352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 1008889885857439768) (lf 8560181045397803286550) (lf 117108257235091)) (node (lf 64325255864341) (lf 8264852997332330070040) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1008906379606097974) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259798) (lf 1130537662727225452) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094446217) (lf 954858789453594670) (lf 1098969576328527910) (lf 101715094446217)) (node (lf 4362543159) (lf 7527046288075924013086) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 137997836484616) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 1107960283043069960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 9003074034455920082956) (lf 4764917767)) (node (lf 3288653833) (lf 1008923970718318659) (lf 8781623057767711047736) (lf 3288653833)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 819744752043212816) (lf 1107966880112836628) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 7896017190651223769104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551710733) (lf 864790089736650804) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040902830) (lf 1062950677531951160) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650327059) (lf 878301993499017246) (lf 8781397866791225835556) (lf 30238650327059)) (node (lf 134702591025317) (lf 7895990173451506008088) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 954868681635692608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825528) (lf 9002641686692668473352) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 9002983976757023670310) (lf 1302559)) (node (lf 106115288703129) (lf 6715425577628246376478) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 1130537656016338952) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 9076861008551869251592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 1098956382188994574) (lf 9731907719)) (node (lf 1400875) (lf 6641512492847125954576) (lf 1153056756886061112) (lf 1400875)) (node (lf 680003) (lf 954857686519414828) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1062939682415673380) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 9076770943156391444500) (lf 1140973577)) (node (lf 35737416622097) (lf 8265006115321614434320) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879339913230) (lf 8265096207105371308084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 140754334285892) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 1008913529518686238) (lf 8560118002699601379364) (lf 118209782145171)) (node (lf 65424633159703) (lf 819738702581776408) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 141304224653501) (lf 7969660047360073564168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509813777) (lf 1008913531129298998) (lf 882806686598234160) (lf 6509813777)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1071941932861472780) (lf 6376054815) (lf 6376054815)) (node (lf 3522863) (lf 6789068428839538032652) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 7969741114352389636108) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 1071975465952673840) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 954849989938020382) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 882790749048438804) (lf 1876163) (lf 1876163))) (node (node (lf 5167521805) (lf 3539321) (lf 9076897040647423164430) (lf 5167521805)) (node (lf 90673421238059478307651596) (lf 711647913478176784) (lf 1153051261475323992) (lf 90673421238059478307651596)) (node (lf 12027736550504384708614) (lf 8265006131814288850990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930637) (lf 1130537658029604902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 819738699561877528) (lf 891795194289455126) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 9298122862643030704144) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 918834387058524214) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 1062977065811017832) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893717) (lf 1008900880973979692) (lf 9003074047650059616292) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 7896161310237346398232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 698134917183275016) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3219847) (lf 8560036922513145774088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 8560172032700990390284) (lf 11074117765)) (node (lf 100617059360903) (lf 10939662414) (lf 1108019656671526960) (lf 100617059360903)) (node (lf 4228309023) (lf 7084360466799689891884) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401540) (lf 3539327) (lf 7969741118750436147220) (lf 918828891648401540)) (node (lf 34637904994343) (lf 7527055287578597376016) (lf 9076897092324469669996) (lf 34637904994343)) (node (lf 1908873) (lf 963865985285799982) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 134150821412912) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 107212585173016) (lf 9076770944255903072278) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 7084324427007554584600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 7822338327135587500096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805122822326) (lf 140753864188020) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 828746454143238280) (lf 1008901980485607470) (lf 7969822193439333613606) (lf 828746454143238280)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 8707691939896383438856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7969669057857863204878) (lf 11208302727)) (node (lf 7046750217) (lf 1135024766928781398) (lf 8707908139066776682552) (lf 7046750217)) (node (lf 141300197744825) (lf 864785693971841068) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 864770297789153296) (lf 8707691946493453205524) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 7084369458605781860368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601153036) (lf 9298023803242437673012) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856913457) (lf 1130538758749208632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517438318590189256710) (lf 878307491057238046) (lf 828752495148138532) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 7084360455804573614104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1008911877164236864) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 639585917098639368) (lf 2072827) (lf 2072827))) (node (node (lf 999886538786652302) (lf 1135006073083625524) (lf 8781695105466144456742) (lf 999886538786652302)) (node (lf 105565532897432) (lf 7822230222052832739358) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 140754333794312) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 9076897037348888281096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10268778629) (lf 3342691) (lf 8560117990604973473806) (lf 10268778629)) (node (lf 11745468587) (lf 684626313432203280) (lf 1153049061109858372) (lf 11745468587)) (node (lf 1728707) (lf 1008900882047959084) (lf 1728707) (lf 1728707)) (node (lf 7584161895) (lf 1130538757407031332) (lf 7584161895) (lf 7584161895))) (node (node (lf 26939175837705) (lf 89619862257680) (lf 9003074038853966594068) (lf 26939175837705)) (node (lf 3288702993) (lf 7822338300747308433424) (lf 3288702993) (lf 3288702993)) (node (lf 15101173905) (lf 963869283820683316) (lf 15101173905) (lf 15101173905)) (node (lf 9224480056519836713138) (lf 1062958374113345606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 107212987826206) (lf 1153022670682914852) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 7822284261949826400280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 116555749425230) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513899808129212) (lf 7969669054559328321544) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 794649) (lf 918839888039215168) (lf 1062950674377408560) (lf 794649)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 9002677717688710758412) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1153003977374351372) (lf 1106053)) (node (lf 6510092305) (lf 107215269249088) (lf 1044942872669356080) (lf 6510092305)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 882790748645785614) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3375473) (lf 9076689875064563744782) (lf 9597722763)) (node (lf 1417261) (lf 9297843639466133225488) (lf 9076770970644182138950) (lf 1417261)) (node (lf 11953868503918561476612) (lf 8264952088618760306734) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726091) (lf 1130504672680280102) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956873) (lf 1134986279256612880) (lf 1153055654958497812) (lf 9731956873)) (node (lf 4362477585) (lf 954842291477528592) (lf 4362477585) (lf 4362477585)) (node (lf 7718215763) (lf 7527136373262611120182) (lf 7718215763) (lf 7718215763)) (node (lf 8389566549) (lf 140754334302278) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 810742501865848876) (lf 8781541981979301953572) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 918817892102406168) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 1135030259721961550) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 210014103650366) (lf 738665108900970504) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 872488965) (lf 3211591) (lf 1062926485121531916) (lf 872488965)) (node (lf 1026919682631049378) (lf 1008918473160097859) (lf 1071984262045827120) (lf 1026919682631049378)) (node (lf 12953559213) (lf 1008893185466564638) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130531059751780372) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 7969669061156398088212) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 7084324422609508073488) (lf 1153055659521900632) (lf 130303739125901)) (node (lf 1777863) (lf 7896125293534955274286) (lf 1777863) (lf 1777863)) (node (lf 110016382146554406048989228) (lf 138001057775664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704458261) (lf 83568118751256) (lf 7305739397988488773654) (lf 5704458261)) (node (lf 8929043885775664726162) (lf 6420178589958019465240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1135007169977630774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 1135014320024813612) (lf 1153055656032239652) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 1008889886931681304) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 698140414741495816) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1153012773199069192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 8707836057283482812428) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 963886874261880899) (lf 9076680890955053170744) (lf 1035927981061849222)) (node (lf 12953575607) (lf 810742498443296812) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 891797948437413910) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 711647910458277904) (lf 9076545763175022510100) (lf 25840603750411)) (node (lf 61026049810471) (lf 783705507516235792) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181295691) (lf 7084369478396991160372) (lf 7181295691) (lf 7181295691)) (node (lf 7449927759) (lf 17181925424) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 783715955963707422) (lf 1153055655092715542) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 8264916047727113371672) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 954868679756595264) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986815065) (lf 6051162634893771505672) (lf 7986815065) (lf 7986815065))) (node (node (lf 1302683) (lf 819754099167117364) (lf 1153022670817132582) (lf 1302683)) (node (lf 3825639449) (lf 7084333437505344225310) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1044920334828765192) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 9002983960264349253640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 9076536752677232869390) (lf 11208417415)) (node (lf 7046897701) (lf 1135030262339436640) (lf 9003074058645175894072) (lf 7046897701)) (node (lf 140750441922748) (lf 9298077842039919706156) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 882795697320525860) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908618) (lf 79170072240144) (lf 7969876226739257507860) (lf 783713206245908618)) (node (lf 3288719405) (lf 8264961079325340647440) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 918833287546896436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662138928) (lf 1044942876092203076) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100615985504407) (lf 107212987547678) (lf 1062939679261065252) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 8264952076524132401176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1008918473160114252) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037500) (lf 8707502788712033533960) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 253969) (lf 100060793167926) (lf 1153051258119880742) (lf 253969)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 137998104920076) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7305550241306580729868) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7231862344203410636812) (lf 1597573)) (node (lf 352291) (lf 1008911880586788928) (lf 972886377069330480) (lf 352291)) (node (lf 1548349) (lf 954849988058923038) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 1098963530759962638) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624270987) (lf 3506545) (lf 9076770939857856561166) (lf 13624270987)) (node (lf 26941055082509) (lf 6715326490739862650896) (lf 8707908156658962727000) (lf 26941055082509)) (node (lf 14295801989) (lf 7896026214343152943150) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 972868789379727398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 878288798956634136) (lf 7305649325995941199894) (lf 5570224147)) (node (lf 91882494649641645491191824) (lf 1134986279256702992) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 8265006136212335362102) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 1130533263338471512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 918828887084204067) (lf 9002983975657512042532) (lf 48929945346069)) (node (lf 135802102669463) (lf 918817894384107544) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 1008922872280514644) (lf 15101272279) (lf 15101272279)) (node (lf 17249042624) (lf 8707601867903835865096) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 140746883989516) (lf 4630683653)) (node (lf 1368103) (lf 1135019264605519939) (lf 1071986461069115440) (lf 1368103)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1098963531162615828) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3539325) (lf 738671705970737172) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 7895981161854204739600) (lf 1153051262549065832) (lf 1062952877763674276)) (node (lf 15637995657) (lf 1008901980485697582) (lf 15637995657) (lf 15637995657)) (node (lf 139104127393965) (lf 118757658394672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687637) (lf 963859940656201752) (lf 9076626829067826954262) (lf 5704687637)) (node (lf 64324987412517) (lf 711652309242986520) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 8265105215404137693238) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1071986464089030764) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 864786790463569966) (lf 1044926379994775590) (lf 101715094462601)) (node (lf 3825655861) (lf 6641602572536254922782) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 747682759421771784) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 1062924286098276360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8707908114877520871436) (lf 4764803079)) (node (lf 2617548809) (lf 116561319690324) (lf 9076689898154307928120) (lf 2617548809)) (node (lf 12819292319) (lf 819749695416352812) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901))) (node (node (lf 81604190059559036492267526) (lf 783715955024183312) (lf 1044916484390125588) (lf 81604190059559036492267526)) (node (lf 91277957880799342247591950) (lf 7527082309176361648144) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1130522266074546232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 7969741127546529169444) (lf 30238650343447)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 1135012667535769664) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852597305) (lf 8559919828922833928200) (lf 7852597305) (lf 7852597305))) (node (node (lf 761877) (lf 954870335466537012) (lf 9076689888258703278118) (lf 761877)) (node (lf 106115288719541) (lf 8264925058224903012382) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1071941932593037320) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 9076842994153359736840) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3440993) (lf 828740400520232974) (lf 1122313)) (node (lf 7046832137) (lf 5829855753602429288464) (lf 9076870042139403075640) (lf 7046832137)) (node (lf 565315) (lf 1135001672419491884) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1130522264732368932) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 8560181044298291658772) (lf 9346855575561)) (node (lf 4362477615) (lf 864770298527350800) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879339946054) (lf 98963563331636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13651122103080490516530) (lf 1071964473856475204) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118209782161559) (lf 963859941058854942) (lf 140748494602276) (lf 118209782161559)) (node (lf 65424767508519) (lf 819738700300075032) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 963882477960216652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 5534689829625983565832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362330137) (lf 963877534855512118) (lf 9076897053841562697766) (lf 4362330137)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1044920335097200652) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 8781289767206029213708) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 9076536751577721241612) (lf 1597575)) (node (lf 1466531) (lf 105560633008192) (lf 140750776483888) (lf 1466531)) (node (lf 8389140541) (lf 1134993975838097438) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 85222083657748) (lf 1892581) (lf 1892581))) (node (node (lf 3020005387) (lf 3408249) (lf 9003083042754686468110) (lf 3020005387)) (node (lf 90671650296583557193433100) (lf 7822131135164449013776) (lf 1153049062452035672) (lf 90671650296583557193433100)) (node (lf 56630687948871) (lf 864786791201767470) (lf 56630687948871) (lf 56630687948871)) (node (lf 68726792478765) (lf 1062940781927301158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 6789149499130388987926) (lf 12013723795)) (node (lf 7717953587) (lf 9298113855443775946768) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 7822338321638029361206) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1130538760896692312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346057) (lf 107213927071788) (lf 9076843009546522525732) (lf 48929945346057)) (node (lf 135802505322647) (lf 1008889885857792024) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493337) (lf 9298167937122211463254) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157438144) (lf 747672308155727880) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 9002839847275296391180) (lf 11074084997)) (node (lf 30239724199943) (lf 117660831105102) (lf 1099009158747635760) (lf 30239724199943)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 140754333892628) (lf 7315726437) (lf 7315726437))) (node (node (lf 918813498284261508) (lf 3441023) (lf 8707601874500905631764) (lf 918813498284261508)) (node (lf 1062952877763625100) (lf 6641611572038928285712) (lf 1153055660595642472) (lf 1062952877763625100)) (node (lf 15637979273) (lf 8265096203806836424750) (lf 15637979273) (lf 15637979273)) (node (lf 1135037413930401964) (lf 129752774836272) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136283283) (lf 1008895936929988632) (lf 1153030366324899862) (lf 117110136283283)) (node (lf 64324987297813) (lf 711652311524687896) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 9298167919530025418806) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 1108015261108060268) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280490633) (lf 954870335063883822) (lf 1107976775717486630) (lf 119307280490633)) (node (lf 3825655833) (lf 774706002561171486) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 828747552714588168) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 140746615554056) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 9076870017950147264524) (lf 4765048839)) (node (lf 7046832167) (lf 1008923977362178134) (lf 9002983986652628320312) (lf 7046832167)) (node (lf 4362592313) (lf 864785691690139692) (lf 4362592313) (lf 4362592313)) (node (lf 9003074085041038983332) (lf 1130538756467507222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 878301992559493136) (lf 7231952420594004721684) (lf 87420906365063)) (node (lf 96218744414351) (lf 8264952072126085890064) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1071957876786708536) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327047) (lf 864777994168983582) (lf 9002758795676143108132) (lf 30238650327047)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 8265105220901695832128) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 9076428662987640897544) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2080563215) (lf 1008905279020490804) (lf 9076770953051996094502) (lf 2080563215)) (node (lf 105565532897460) (lf 7084360459103108497438) (lf 105565532897460) (lf 105565532897460)) (node (lf 761933) (lf 1107970729612066824) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 1153051256106614792) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10268778631) (lf 3539297) (lf 1107963581577953294) (lf 10268778631)) (node (lf 3154485291) (lf 6715299469142098378768) (lf 8560181070686570725444) (lf 3154485291)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 1008885487811190800) (lf 1153040261795479572) (lf 26939175854089)) (node (lf 62126769446959) (lf 864770300809052176) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644899552838074382) (lf 954862084565925940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 1130522267014070342) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 86868935073822) (lf 8707691955289546227748) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 9297978751853001097240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1135019264605814860) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 8559955857719852957704) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092319) (lf 100066497790006) (lf 891813885987192880) (lf 6510092319)) (node (lf 2056381) (lf 864777995108745246) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 1130534357749841932) (lf 778319) (lf 778319)) (node (lf 3326257) (lf 7231790286609372577804) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 828739301008605196) (lf 1335443)) (node (lf 99517413499013) (lf 1135014321366990912) (lf 1098997064119550000) (lf 99517413499013)) (node (lf 499757) (lf 9298113863140357341214) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1130512368053829652) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3187075) (lf 6124994653782087483412) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 9297870661063897497616) (lf 9003083083436616695896) (lf 90673421238057828838834188)) (node (lf 15503909063) (lf 864786793483468846) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 1130538757541249062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 864780748853870616) (lf 972859988790083606) (lf 1220629)) (node (lf 12148170899) (lf 1008885488885170192) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 954863182198456374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 1130533264412213352) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945329673) (lf 1008913530458210348) (lf 9076861023945032040484) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 8265096191712208519192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1130480481410842632) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 8707610875103090622472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 8781532961585907662860) (lf 13221601413)) (node (lf 127005875364007) (lf 7516831811) (lf 140753863868464) (lf 127005875364007)) (node (lf 516151) (lf 7527082324569524437036) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 85222217875478) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 123158389325859) (lf 8560036929110215540756) (lf 1171471)) (node (lf 26941189316623) (lf 783705505234534416) (lf 1153055660864077932) (lf 26941189316623)) (node (lf 15638143113) (lf 9298122879135705120814) (lf 15638143113) (lf 15638143113)) (node (lf 7584211023) (lf 138005084799024) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283269) (lf 1134996726496591896) (lf 1153040261929697302) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 7527046284777389129752) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 7896125303430559924288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 140754334679156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972861642219094152) (lf 1008913530592428078) (lf 8560118003799113007142) (lf 972861642219094152)) (node (lf 35737953542169) (lf 774706004842872862) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 891797947497889800) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 9076626821371245559816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 9076473702282449567758) (lf 13355786375)) (node (lf 3825606693) (lf 123152819290147) (lf 8781695115361749106744) (lf 3825606693)) (node (lf 141300197728441) (lf 918828887218683948) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 90170355744804) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 878307490117713936) (lf 9002839851673342902292) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 7527091316375616405520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480331) (lf 918833285265195060) (lf 15906480331) (lf 15906480331)) (node (lf 62129722695729) (lf 140754334187576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301523) (lf 918823944785068062) (lf 882795691481890852) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7527082313574408159256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 9298167925027583557696) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 6789041405042750504968) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459926) (lf 1135014320561684532) (lf 9003056034351061729318) (lf 999903581552459926)) (node (lf 105565532881048) (lf 7896017198347805163550) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980386013) (lf 698136016963354636) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 5534662810227242549260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268844169) (lf 3178861) (lf 8781478919489890746382) (lf 10268844169)) (node (lf 11611234443) (lf 7822104113566684741648) (lf 1153051260133146692) (lf 11611234443)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 925801) (lf 140754334023716) (lf 925801) (lf 925801))) (node (node (lf 3288473613) (lf 79172353941520) (lf 1153051256911921172) (lf 3288473613)) (node (lf 7583703085) (lf 7896125277042280857616) (lf 7583703085) (lf 7583703085)) (node (lf 1843345) (lf 9298122882434240004148) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 1130533262130511942) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 1134996726899245086) (lf 8560172045895129923620) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 7896071238244798824472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 1008923970718318670) (lf 5973401625) (lf 5973401625)) (node (lf 9335178535360133824700) (lf 8781325793804024987656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 532497) (lf 918839882200670272) (lf 1071957873766367280) (lf 532497)) (node (lf 2056383) (lf 864777997390446622) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 7231799293808627335180) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 1138821) (lf 3359035) (lf 6125057699778824273932) (lf 1138821)) (node (lf 10625756967207314849808) (lf 954870336271843392) (lf 1071964470836232240) (lf 10625756967207314849808)) (node (lf 2056363) (lf 8265060166213724373022) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 1044920335231418382) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476770955) (lf 3408241) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 26941055131685) (lf 6346391609265000529936) (lf 8707908146763358076998) (lf 26941055131685)) (node (lf 11953940561512599404548) (lf 810743597954924590) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 882796796832153638) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 1153056754470141972) (lf 9731940489)) (node (lf 7583834161) (lf 963849490866487312) (lf 7583834161) (lf 7583834161)) (node (lf 5704933395) (lf 864791189248278582) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 1044953871208480856) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 819749701120606252) (lf 9076689887159191650340) (lf 1253401)) (node (lf 135802505339063) (lf 7822338305145354944536) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 8265105231896812109908) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720439936224313406) (lf 6789140484234552836104) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1071933684510490636) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1008918479804039244) (lf 1099005860212703280) (lf 1026915284114751620)) (node (lf 16980123837) (lf 9298167906335885885470) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1062934734143586324) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3441021) (lf 8559964871516177481748) (lf 95117487743115)) (node (lf 130304812884133) (lf 7527046280379342618640) (lf 1153056759033544792) (lf 130304812884133)) (node (lf 1908935) (lf 8265060175009817395246) (lf 1908935) (lf 1908935)) (node (lf 139104127639725) (lf 107762541953072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 107212584894488) (lf 7969822184643240591382) (lf 46732801155093)) (node (lf 1482805) (lf 6715326495137909162008) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 7896161326730020814902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 1108013062084804712) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 810743601377476654) (lf 1153056755543883812) (lf 84122774184073)) (node (lf 35737953558581) (lf 9298167903037351002136) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154291384394) (lf 1130485978969063432) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3449251) (lf 828737101985349640) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3391829) (lf 9002983962463372509196) (lf 1105927)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 7969885253729721565240) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1130522263792844822) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863536651) (lf 878288798419763216) (lf 828743699055116308) (lf 43433863536651)) (node (lf 61026049777679) (lf 9297942718657935556624) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 7527091336166825705524) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 882806692436803640) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087049461892) (lf 783713201077731358) (lf 1153056754604359702) (lf 954862087049461892)) (node (lf 134702322573477) (lf 774702706307989528) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 963875879145553984) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 6124949611188743929864) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269907) (lf 864790095440904244) (lf 8560172046994641551398) (lf 1269907)) (node (lf 532537) (lf 783713201815928862) (lf 532537) (lf 532537)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 9076770936559321677832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 747675606690611214) (lf 13355901063)) (node (lf 7046733833) (lf 1135030264486920288) (lf 9076861034940148318264) (lf 7046733833)) (node (lf 140750441922744) (lf 954857684640317484) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 891802896575283236) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908614) (lf 107212048023568) (lf 8560172037099036901396) (lf 783713206245908614)) (node (lf 35737416622125) (lf 819734304535265296) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197556295) (lf 9298077846437966217268) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792527921200) (lf 1130531062973005892) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118208171548823) (lf 954852741804097566) (lf 1071946878650023972) (lf 118208171548823)) (node (lf 1499191) (lf 810731503327019032) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 7896161338824648720460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585662906428) (lf 8781289765007005958152) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 532511) (lf 954863187500105782) (lf 9003083055948826001446) (lf 532511)) (node (lf 516139) (lf 819741998834958366) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 828747552983023628) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 7969633027961332547596) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7969732107153134878732) (lf 1138823)) (node (lf 1351843) (lf 1008911876090257472) (lf 1044943972181000240) (lf 1351843)) (node (lf 4362575925) (lf 963857187447881758) (lf 4362575925) (lf 4362575925)) (node (lf 17248821465) (lf 698140415546802196) (lf 17248821465) (lf 17248821465))) (node (node (lf 13624500363) (lf 3506547) (lf 8781695092272004923406) (lf 13624500363)) (node (lf 59926672416805) (lf 7084261372214724771856) (lf 8781695132953935151192) (lf 59926672416805)) (node (lf 117111747289221) (lf 8264961095818015064110) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 774708756306296856) (lf 7969732112650693017622) (lf 10134659219)) (node (lf 1466419) (lf 7896161305839299887120) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 864791191529979958) (lf 16309215443) (lf 16309215443)) (node (lf 64328208916533) (lf 1130534362850115672) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910025) (lf 918828892922937388) (lf 9076770951952484466724) (lf 1677910025)) (node (lf 135801968418983) (lf 9298077831044803428376) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 9298167936022699835476) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 9002749773083725561864) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 7969822179145682452492) (lf 4630814725)) (node (lf 3691372583) (lf 1135019269370642508) (lf 1099008059235991600) (lf 3691372583)) (node (lf 1135012671898681516) (lf 783720898397323308) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990819) (lf 1130537656821645332) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 3359103) (lf 6789140490831622602772) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8264916043329066860560) (lf 9076870068527682142312) (lf 1062944631225090188)) (node (lf 1777861) (lf 95665028448302) (lf 1777861) (lf 1777861)) (node (lf 1135037413930598604) (lf 138003205521456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840614172431630340) (lf 963853888912908312) (lf 1153022669743390742) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7822131139562495524888) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 963870383332311094) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986798679) (lf 1130534364192292972) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280507017) (lf 95662746656814) (lf 1062940778772693030) (lf 119307280507017)) (node (lf 4362543159) (lf 6715389548831227346974) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1130494775062216712) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 1071931485487235080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 9003056020057410568204) (lf 4764852231)) (node (lf 7046750245) (lf 1135023665269669972) (lf 8560262128882793775160) (lf 7046750245)) (node (lf 12819226783) (lf 7896026213243641315372) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723237347941498886) (lf 878297594512916496) (lf 1071938082557001748) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 810727102998806544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 819754095744565300) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 1044936279022436408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 8560036937906308562980) (lf 47830836387863)) (node (lf 134702859493557) (lf 7527055291976643887128) (lf 134702859493557) (lf 134702859493557)) (node (lf 47834326425623) (lf 7896161332227578953792) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852466233) (lf 8707493781512778776584) (lf 7852466233) (lf 7852466233))) (node (node (lf 761869) (lf 963869287243235380) (lf 8560262118987189125158) (lf 761869)) (node (lf 101717107974297) (lf 783713204097630238) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 1130534357481406472) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 1153049057083326472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 1044913185855242254) (lf 9739988966106397196292)) (node (lf 7046897673) (lf 6346364587667236257808) (lf 1153052358839484472) (lf 7046897673)) (node (lf 581699) (lf 7896161321232462676012) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1044925283906158628) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 963849490866397200) (lf 8707836061681529323540) (lf 1140973581)) (node (lf 3288719377) (lf 7822284257551779889168) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423038629232654) (lf 1135006070466002996) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 1130537660042870852) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 1008895937332641822) (lf 7305739405685070168100) (lf 100615985488019)) (node (lf 30239992635415) (lf 7896026202248525037592) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 9298122895628379537484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 666607514862911496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509813785) (lf 1008906383028650038) (lf 1153055656166457382) (lf 6509813785)) (node (lf 1548467) (lf 819742001116659742) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 1130531059214909452) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 6051198665889813790732) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 747674507178983436) (lf 1204363)) (node (lf 1351717) (lf 107215269527616) (lf 1044953867785797680) (lf 1351717)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 828747553519894548) (lf 1925349) (lf 1925349))) (node (node (lf 5167489035) (lf 3424633) (lf 9076870019049658892302) (lf 5167489035)) (node (lf 90673421238059478307651620) (lf 7895918111459421437968) (lf 9003074076237361938520) (lf 90673421238059478307651620)) (node (lf 47834057990151) (lf 7822284274044454305838) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722662989) (lf 1071947981182058534) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 9076545764274534137878) (lf 14161207443)) (node (lf 3691405331) (lf 8265105194513416765456) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369477) (lf 7896125297933001785398) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 140751985139800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 963864889196724268) (lf 1153049058962374692) (lf 1677893641)) (node (lf 135801968320663) (lf 83570400542744) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1135024762163953750) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 6789149491433807593480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 9076626823570268815372) (lf 13221568645)) (node (lf 56628540203047) (lf 123151745400899) (lf 1108016358136594480) (lf 56628540203047)) (node (lf 532543) (lf 783720900679024684) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3473791) (lf 6789149498030877360148) (lf 918828891648401546)) (node (lf 1433647) (lf 6715398548333900709904) (lf 1153056760107286632) (lf 1433647)) (node (lf 1908953) (lf 954858786031042606) (lf 1908953) (lf 1908953)) (node (lf 9298226494919463764140) (lf 138004547862576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190661) (lf 1008889885857701912) (lf 8560262110191096102934) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 9297870665461944008728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 1135007169977909302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928128694) (lf 1130537662861443182) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119309428007061) (lf 963865983540813870) (lf 140748628820006) (lf 119309428007061)) (node (lf 466999) (lf 7822194193255813709854) (lf 466999) (lf 466999)) (node (lf 1826971) (lf 1130504670667014152) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 7969822176946659196936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 1153052355886694412) (lf 9597689991)) (node (lf 3825524745) (lf 117660831318102) (lf 9076770962947600744504) (lf 3825524745)) (node (lf 4362543153) (lf 7896071249239915102252) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 864770297587589136) (lf 7305739396888977145876) (lf 96216999387271)) (node (lf 131403384938639) (lf 810727105280507920) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 8265006135112823734324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946281) (lf 1130537659237564472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 9076545771971115532324) (lf 47832447049751)) (node (lf 134702859460757) (lf 783709905562746904) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 963875880890449984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 6051171642093026263048) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10551960982613777367054) (lf 1008913530995081268) (lf 1153040263003439142) (lf 10551960982613777367054)) (node (lf 864792845495992472) (lf 7527082316872943042590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1024093) (lf 1130538755527983112) (lf 1024093) (lf 1024093)) (node (lf 3490079) (lf 9003083039456151584776) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3162467) (lf 140747018207246) (lf 84122371432581)) (node (lf 3020251147) (lf 7084234350616960499728) (lf 9076770969544670511172) (lf 3020251147)) (node (lf 1630403) (lf 963864885774172204) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1098968479434702884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473615) (lf 1008913528579162128) (lf 9003056024455457079316) (lf 3288473615)) (node (lf 62125695688721) (lf 9298023783451228373008) (lf 62125695688721) (lf 62125695688721)) (node (lf 1843405) (lf 9298113875234985246772) (lf 1843405) (lf 1843405)) (node (lf 16577880243) (lf 1044943975603830854) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 89620801781790) (lf 9002839860469435924516) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7527136356769936703512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 963886874261880910) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345131196) (lf 1153002877594271752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 204817) (lf 107214598438966) (lf 972878680487821360) (lf 204817)) (node (lf 1564851) (lf 7822284265248361283614) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 698139315632504846) (lf 6375989279) (lf 6375989279)) (node (lf 3375413) (lf 7969660049559096819724) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 882782497342357516) (lf 1597587)) (node (lf 125906229502117) (lf 112155421147203) (lf 1108004263508508720) (lf 125906229502117)) (node (lf 8389107757) (lf 8265105202209998159902) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 972862741596012564) (lf 1925351) (lf 1925351))) (node (node (lf 3020005381) (lf 3219847) (lf 675621311187435540) (lf 3020005381)) (node (lf 90673421238059478307602444) (lf 6420241635954756255760) (lf 9076870059731589120088) (lf 90673421238059478307602444)) (node (lf 14430036103) (lf 9298023799943902789678) (lf 14430036103) (lf 14430036103)) (node (lf 62129722466349) (lf 140748629696550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3556941843) (lf 864774695835664408) (lf 1071939182068629526) (lf 3556941843)) (node (lf 16308936883) (lf 9298167898639304491024) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 963870381587415094) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 1071984265065775208) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825410057) (lf 94568939651116) (lf 1153051257985663012) (lf 3825410057)) (node (lf 9076626847213796245654) (lf 8265105198911463276568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 698136016694919176) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 8781397851398063046664) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 9002893890470824935436) (lf 11074183301)) (node (lf 819750800901554310) (lf 13087146062) (lf 140753998102576) (lf 819750800901554310)) (node (lf 4228243487) (lf 810742496161595436) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 828747553654112278) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 734170311808974864) (lf 8707610881700160389140) (lf 25840603766799)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 9076897093423981297774) (lf 61026184060967)) (node (lf 1044953874094915720) (lf 1008901981559586862) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584210991) (lf 135250333057072) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 1135014318682636312) (lf 9076843001849941131286) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 774702704026288152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 8265060184905422045248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913385) (lf 140753998405750) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667668) (lf 95668451278894) (lf 8707691956389057855526) (lf 972878684850667668)) (node (lf 4362543157) (lf 9297933719155262193694) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1130512367248523272) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1153022668803866632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 6125057700878335901710) (lf 10134610055)) (node (lf 3288637449) (lf 123156241973344) (lf 9003056044246666379320) (lf 3288637449)) (node (lf 106115624304824) (lf 7822338316140471222316) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 137999715532836) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 918813493921603600) (lf 9076626827968315326484) (lf 6420178585566483398790)) (node (lf 1071961176664260750) (lf 819734302253563920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980237) (lf 7822338320538517733428) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662171752) (lf 891820488761327684) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615582834835) (lf 918821190502998046) (lf 891802890870849572) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 810731501045317656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1135012667536048192) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 7305550239107557474312) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459918) (lf 864791194952532022) (lf 9076843010646034153510) (lf 999903581552459918)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 738675560435449868) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 684626317392527492) (lf 3309933) (lf 9002839848374808018958) (lf 684626317392527492)) (node (lf 15772000427) (lf 7895891089861657165840) (lf 1153056757691367492) (lf 15772000427)) (node (lf 55531042086981) (lf 7084360467899201519662) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638249700) (lf 91269867372582) (lf 15638249700) (lf 15638249700))) (node (node (lf 3288473609) (lf 107212048302096) (lf 9076870022348193775636) (lf 3288473609)) (node (lf 35737416605713) (lf 8265060158517142978576) (lf 35737416605713) (lf 35737416605713)) (node (lf 15034056848) (lf 1008905280094470196) (lf 15034056848) (lf 15034056848)) (node (lf 7852679253) (lf 1130534361642156102) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900690) (lf 1134993975838007326) (lf 9002893903664964468772) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 117655261069390) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652382) (lf 9076473698983914684424) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 794641) (lf 918841539252813888) (lf 1098979471933243440) (lf 794641)) (node (lf 1466539) (lf 9298023791147809767454) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 85221681004558) (lf 14967038111) (lf 14967038111)) (node (lf 3522869) (lf 7969669056758351577100) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 738667307924226060) (lf 1204357)) (node (lf 303139) (lf 963875879145463872) (lf 1098986069003108400) (lf 303139)) (node (lf 2056347) (lf 918821192918990878) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 1071941932995690510) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624254603) (lf 3457393) (lf 8781623034677966864398) (lf 13624254603)) (node (lf 59926403964965) (lf 6420178585559972954128) (lf 9003056051943247773766) (lf 59926403964965)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 891803996086911014) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 734173610880778264) (lf 738672805482364950) (lf 79724123619464)) (node (lf 7583703057) (lf 1008885487811280912) (lf 7583703057) (lf 7583703057)) (node (lf 14430150867) (lf 7822284278442500816950) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 1130531064315183192) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 878301994438541356) (lf 8560262117887677497380) (lf 1677910037)) (node (lf 101717107859607) (lf 7896125281440327368728) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 963886876006727764) (lf 14564384981) (lf 14564384981)) (node (lf 141304224555201) (lf 7969732104954111623176) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1098955282677366796) (lf 1409392645)) (node (lf 1026919682161262724) (lf 112157702848579) (lf 1108013059601662000) (lf 1026919682161262724)) (node (lf 12685058221) (lf 1134993975838375966) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130533258775068692) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3473789) (lf 1153003977911222292) (lf 112709673787531)) (node (lf 130303739076749) (lf 774698305979777040) (lf 9003074085033454960744) (lf 130303739076749)) (node (lf 1630345) (lf 954858784151945262) (lf 1630345) (lf 1630345)) (node (lf 139104127590573) (lf 108862053597232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556941829) (lf 954852741401444376) (lf 8560117995003019984918) (lf 3556941829)) (node (lf 31339638579237) (lf 7084261376612771282968) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 8265096208204882935862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 1130538761970434152) (lf 974935) (lf 974935))) (node (node (lf 101715094462613) (lf 819750800632234030) (lf 828753594659766310) (lf 101715094462613)) (node (lf 3825655861) (lf 1134990677303492632) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 738675560167014408) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 972852292208689160) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 9076770938758344933388) (lf 1543577607)) (node (lf 3288653861) (lf 1008922871206674499) (lf 8560181064089500958776) (lf 3288653861)) (node (lf 12953575583) (lf 7084369473998944649260) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 774708755769425936) (lf 882786895388868628) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 6715425569931664982032) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 99740291179273090748661770) (lf 819754093462863924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 1130511270958104632) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813060) (lf 878297595452440606) (lf 747687701318516772) (lf 954862087250813060)) (node (lf 134702322573461) (lf 6641611576436974796824) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 1008911876090347584) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 630578717843881992) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269899) (lf 98966985883700) (lf 7969885243834116915238) (lf 1269899)) (node (lf 4362543129) (lf 7822203200455068467230) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 1062934733338279944) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 1153040260990173192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8560036925811680657422) (lf 13356032135)) (node (lf 3825606665) (lf 138549404860528) (lf 1153051259327840312) (lf 3825606665)) (node (lf 140750441906360) (lf 963864884029276204) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257831) (lf 1130512369127571492) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 954852740864573456) (lf 9002893894868871446548) (lf 783713206178758790)) (node (lf 26941189365777) (lf 9297978747454954586128) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028197556239) (lf 963869282075787316) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 1062957274601717828) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 1098968476816900132) (lf 100615582834823)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 954875278705459276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585126035516) (lf 9002650693891923230728) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 794655) (lf 963870386754863158) (lf 9076870032243798425638) (lf 794655)) (node (lf 417835) (lf 7822239229252087496734) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 882790748511567884) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 8559928838321111941132) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8560027917512914272268) (lf 1204359)) (node (lf 1368227) (lf 1008913531800387648) (lf 1071965570347876400) (lf 1368227)) (node (lf 4362575917) (lf 1008893184392675358) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 738675560972320788) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 9003056021156922195982) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 7526983229984559317008) (lf 9003056061838852423768) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 819750797209681966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722712141) (lf 1044926383417786406) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013707411) (lf 878296495538143256) (lf 9076536757075279380502) (lf 12013707411)) (node (lf 3691421747) (lf 8265096187314162008080) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9298023804341949300790) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1130537661385048152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410071) (lf 918841537910636588) (lf 8707908128071660404772) (lf 3825410071)) (node (lf 135801968418967) (lf 954846689524039704) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 1135023662652325972) (lf 14564384921) (lf 14564384921)) (node (lf 141304157438144) (lf 9076536749378697986056) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 8560117989505461846028) (lf 9463472261)) (node (lf 3691307015) (lf 117658683621454) (lf 1108015258624950320) (lf 3691307015)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1130538756333289492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3383707) (lf 7231862348601457147924) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 774698308261478416) (lf 1153052362060709992) (lf 1062952877763674252)) (node (lf 1908933) (lf 1135002771931119662) (lf 1908933) (lf 1908933)) (node (lf 1135037413930598572) (lf 127553751547952) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516071190675) (lf 963877532842246168) (lf 1153029266813255702) (lf 99516071190675)) (node (lf 64325255864357) (lf 7895918115857467949080) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 9298122883533751631926) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 1099008061853302892) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 107214061289518) (lf 1071947978161651750) (lf 119309428007063)) (node (lf 35737953558553) (lf 7084324430306089467934) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 85221278351368) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 1098953083654111240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 9076842996352382992396) (lf 2617434119)) (node (lf 3825606695) (lf 1135023667417153620) (lf 8707836081472738623544) (lf 3825606695)) (node (lf 864796144030826654) (lf 8264961094718503436332) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547813) (lf 1098963531296833558) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 810737552788455440) (lf 1098959680723877908) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 7822230214356251344912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 16040935598) (lf 1130531062167699512) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447000599) (lf 819741998096760862) (lf 8707610890496253411364) (lf 47832447000599)) (node (lf 101716973625493) (lf 783709903281045528) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 8265096213702441074752) (lf 65426780905495) (lf 65426780905495)) (node (lf 7047159865) (lf 8781280757807751200776) (lf 7047159865) (lf 7047159865))) (node (node (lf 1279072875734794252) (lf 963877534721294388) (lf 8781623047872106397734) (lf 1279072875734794252)) (node (lf 106115288719513) (lf 9297942726354516951070) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 1098963530357309448) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 8781713103371979554824) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 1071934784022118414) (lf 84122371432583)) (node (lf 10920940896786848202788) (lf 6420151563962208682000) (lf 9076897063737167347768) (lf 10920940896786848202788)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1130531060825522212) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 963877532305375248) (lf 9002983966861419020308) (lf 26939175854093)) (node (lf 7583703087) (lf 7896071233846752313360) (lf 7583703087) (lf 7583703087)) (node (lf 12322920488879339945998) (lf 7896161325630509187124) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 140750642962500) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 7969822192339821985828) (lf 118208171532435)) (node (lf 65424633258023) (lf 8264961083723387158552) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1008918474234003532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 6789068426640514777096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362330129) (lf 1008906378532118582) (lf 1153056755678101542) (lf 4362330129)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 1062934733606715404) (lf 778327) (lf 778327)) (node (lf 3506479) (lf 6124985642184786214924) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 7231871351402665394188) (lf 1335435)) (node (lf 3557138469) (lf 1135012670153392192) (lf 1062968266563715120) (lf 3557138469)) (node (lf 499765) (lf 8265096195010743402526) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885))) (node (node (lf 3020038157) (lf 3449251) (lf 1153052356020912142) (lf 3020038157)) (node (lf 90673421184014633310388236) (lf 8264852992934283558928) (lf 9076861052532334362712) (lf 90673421184014633310388236)) (node (lf 12027736546106338197510) (lf 7896071250339426730030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722662957) (lf 1098969578946330662) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161436819) (lf 819744752580083736) (lf 1153012774138593302) (lf 14161436819)) (node (lf 7717969971) (lf 963849492611383312) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158341) (lf 8265060179407863906358) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 140754334449752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 1008900885470511148) (lf 8781713118765142343716) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 1134990677303214104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1135030259722092640) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 7969741112153366380552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 7969876222341210996748) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 123158389325902) (lf 140753461166128) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1130493676490096662) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3506559) (lf 7231871355800711905300) (lf 918828891447050372)) (node (lf 26941189349415) (lf 7084333429808762830864) (lf 1153052362329145452) (lf 26941189349415)) (node (lf 1777801) (lf 8265105211006091182126) (lf 1777801) (lf 1777801)) (node (lf 1135037413527748780) (lf 130852286480432) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 8781623039076013375510) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 6420241640352802766872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 918839882334961728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 140754334629998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007049) (lf 1008901984982138926) (lf 7305739406784581795878) (lf 119309428007049)) (node (lf 3825655833) (lf 7895981169550786134046) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 882790748243132424) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 8560117987306438590472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 7305586271203111387150) (lf 10134560903)) (node (lf 7046897703) (lf 1135024764781297750) (lf 1153040264211398712) (lf 7046897703)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 864780748316999696) (lf 7969822183543728963604) (lf 96217938927759)) (node (lf 855780147877691534) (lf 9297969740255699828752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052438445024641036) (lf 864790092018352180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856946225) (lf 1107986673805738040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832446984199) (lf 864777994370547742) (lf 1153012775078117412) (lf 47832446984199)) (node (lf 134702322458773) (lf 9297942723055982067736) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 9298122889031309770816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693417238545760312) (lf 6124958618387998687240) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 855771350710796430) (lf 98966986162228) (lf 8707908129171172032550) (lf 855771350710796430)) (node (lf 101717040857240) (lf 810734799580200990) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101305045) (lf 140747891343368) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 9076870015751124008968) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9731907717) (lf 3309923) (lf 7969822180245194080270) (lf 9731907717)) (node (lf 7181017131) (lf 7526956208386795044880) (lf 9076843027138708570180) (lf 7181017131)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1107975678689460260) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 79172353679376) (lf 9076843000750429503508) (lf 1140957193)) (node (lf 4362477613) (lf 918813494055895056) (lf 4362477613) (lf 4362477613)) (node (lf 1679505) (lf 8265105214304626065460) (lf 1679505) (lf 1679505)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 86868935335966) (lf 9076626836764408348708) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 864774696573861912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 1008922871206674510) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345000124) (lf 6789077433839769534472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 532505) (lf 1135007172595253302) (lf 1044936275599491120) (lf 532505)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 698140415144149006) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 8559955859918876213260) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 972854491231944716) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 954875284275494988) (lf 140751984590896) (lf 125905692565637)) (node (lf 1024061) (lf 963857189192777758) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 1130522263658627092) (lf 1990887) (lf 1990887))) (node (node (lf 5167489029) (lf 3375485) (lf 6789077440436839301140) (lf 5167489029)) (node (lf 95119232770189) (lf 6641602564839673528336) (lf 1153052360986968152) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 918829986730311726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 140754334040102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704425491) (lf 878307490654584856) (lf 1107967979624464406) (lf 5704425491)) (node (lf 12282388627) (lf 1134986279256981520) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1008906378532208694) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1130534363923857512) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972893705) (lf 107213927350316) (lf 9076870031144286797860) (lf 5972893705)) (node (lf 9076653869361651826838) (lf 963853890657894424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 698139315229851656) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 9002758780282980319240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 8560181039900245147660) (lf 13221666949)) (node (lf 1035927981531652258) (lf 138549404860494) (lf 7305793459875714990136) (lf 1035927981531652258)) (node (lf 516143) (lf 7896017206044386557996) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1130504671606538262) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 878285499884830736) (lf 8781397857995132813332) (lf 43432789811215)) (node (lf 61026184060943) (lf 7895990169053459496976) (lf 1153056760509939822) (lf 61026184060943)) (node (lf 1663051) (lf 9298167915131978907694) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 138005219033136) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954846693886673028) (lf 774708756708950046) (lf 1153049058022850582) (lf 954846693886673028)) (node (lf 101716973740197) (lf 7822194189957278826520) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 918839884616663104) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913369) (lf 140754334695542) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667656) (lf 107214061568046) (lf 9002839861568947552294) (lf 972878684850667656)) (node (lf 3825639449) (lf 6641611579735509680158) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 972862740790706184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 8707836055084459556872) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 738668407435853838) (lf 11208351879)) (node (lf 7046832165) (lf 123152819290179) (lf 9076843020541638803512) (lf 7046832165)) (node (lf 1153027620231151800) (lf 7896125292435443646508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 918841536031588368) (lf 1153022669609173012) (lf 711647915559436422)) (node (lf 1071961176664227982) (lf 7822239221555506102288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 7896125296833490157620) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510992432) (lf 1130512371275055172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 89620801503262) (lf 972867685371478052) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 954875276826361932) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 7969633025762309292040) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 864791188510081078) (lf 1153049059096592422) (lf 8191210140077751713934)) (node (lf 499763) (lf 810734801861902366) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 747682759690207244) (lf 16980353237) (lf 16980353237)) (node (lf 3424553) (lf 639588116121894924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138699) (lf 3342701) (lf 9076626824669780443150) (lf 1138699)) (node (lf 11745452171) (lf 8264825971336519286800) (lf 8560262136579375169606) (lf 11745452171)) (node (lf 46734412128261) (lf 810743595673223214) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 137999849750566) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 1134986279256350736) (lf 1153052356423565332) (lf 79724190736521)) (node (lf 62126769446957) (lf 918813496337596432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 1130537660177088582) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026202252887867526) (lf 783720904101576748) (lf 7969885242734605287460) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 864774698855563288) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 1135024762163740750) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652350) (lf 1153003977105915912) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794689) (lf 105564055650368) (lf 1107986671322202160) (lf 794689)) (node (lf 1466523) (lf 918821190637289502) (lf 1466523) (lf 1466523)) (node (lf 123160269340830) (lf 137998239137806) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359031) (lf 8559964867118130970636) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50be45387e791121f9aa16c651045150ae29585be8b3f1aec180859ea8531a043655427810602c2847c6ed0e350e16376864d0e3507761f883eb0bf607721c0c38507021022842c6bb25ad41162248396a06718b400f502fa10a423a816d045205a40cc81754258c26508e30a86caa11f41dc83c874920f94216842874f0e964222842d0850e9a423a7f3c74f1fcd413641988a310751f8ea1187e2a08b4134822874b208141363a7874d209940ce3a490328e731d643c647358e6a187c39c5423914622c2a10c1f503fa2e8a100c201174607c4599420183d2080461142458ce20912a0fc1f503c62ccaa0ec4452705506e35f93baa8331af49dd541781c209ec04182b0a82b0fdc155541388e6175c2ec848ea823118c223940b83fa502a405c8b907d22054405540f86ea50364598803912e200aa05c1f503c62cc2a04c6130d95501e3998731072a159aa02c38b0acd500e22286ca8f3307f43cc540183f607d40f18b26a7ff020c05953fd838e02ca9fdc5090df14fe604180dea7ef0b5c07253b3868204f29d8d3b127654fd6108827b003d4fce222845ca7e3197c24b53ef8cda1b3224bc46d092d4a86950874b0e924952950d26f0e9e4a829f6c66b0d914fae236805309314fa618c8408a7cf1d0439f924ca7cb00fc09f53e3841e19b431753e1a7c22b5c3818acea7c31c143848b12913b22743d848219042226c3d748ad915a22bc42153df801e005406f53dd84f20b5a704c4231c11211e44b8846a7b730640f18b10a7b32bcc9ebc1e515314f5658d81e318454f4e330867ca7a310cc22b4895914a1d4c3d2c7a511291d862e38760890b11ac24253cf913620829e6c1f715e5427e0ca818d033a427a9e5ca6b03ca29d2377c75b0ddd4f260cc851b17351bbe37785bea78f1c5c3bb53c5821a04fa9e1c1db089a03929e0c4c10b8a135a05cc1650bfa077a05ac0b5000a02e2368c44b0da11c3e389870f0c5d4efe393877ca77b1074350876683b7070c0ed53bb8ba21a6496b53b9a6c21f4a3ccc1f503f62df23bcc5e10ef1051e3ac87770ef21bb4323862e82830504003814688cf0834019864f06a2089a232c46707d611923cbc0010f321e5a24fc065093d4ede96688668f83225c3e0449f88ea158c337849ea76b158c9d553b3a42a47dc3a39226a7634ec48fa874524394ec63a7874323fd4ebe107838704854eb61cd85690632141c0a253ab872a4e629d4c6410cf94e9e376838b0e6d0c861908408a74b46e43a191c0a7471d3c3a291d2a7430c641cc539f821a05fa848d39f2122422c3a7907ea73f4e7c842874520ed4e7e3a3874320f14e76239820d0082007a9cdc5070b7d382613c82a89c0f382470385be903f219440f53998dda1cda047c1c7011d215e4408856a72f022c06f53958cd619cc16c53938baa172463d53918bd617d463452ef91061b9241ed2ef10794e3e34086c8a71b19c4121538b841e09129c4c10d02f120e641c88af10cd4e1e0988137003d4e16312871aa70709e416e53818bba14da9bfc66f26fb11d424f537b88ea19cc24f5379841e19cc122481b8d1a0a523dbc81b111e1eda9bbc42508c54dd645788388f7b22043de53738dda1c623fed35b0b051eae3d587fca6e3176c214936f8eb21de29b6c89d10314dae3398242909722bc42553698f8a21a23d3c7a710794d9e45187e2a6cb4b4c4345363909622bc44f485190e221429b0c7a5109d1f6640f88650fb14d7e2f084e2a6bb108c98e535b9032227442a47c78ff2225c3e353598386071c06f53578cf6488a9aac70508321d929a9c67b042e45829a8c3a308b94d3e3949340a69b4cd4370534b8ff2225c45253498cd24cfc3995347915a22bc3fa534584f20b629a1c6130e654d0633d9338a67f187c31286c8a67b184c30a86c8a67717cc97148a18cd21cca3d1c8a10d361e8c44286e4a6731aec99393378dc64cd645688af11054cc635d9330a66704ec246853ea6634bfc34d88a70dc2221e3d38886a5ff106c97f532f87564bda996d2cd113d4cae4589329a5a64c52993c5f30d761df2992c42308b94c5620b9314a6470f44963532187fa0b8298fc2110426102298ec279055d4c6e26585bea6331d6421586ab0ef54c5e33d86e28f5b1eb43ff8374a62b17543828764a62710c497b47c591461f12988d2f908ad4c3e27082aaa61b036c0ee47f791461fda985c47708f216fa984c5750a021492983c5010aa94c1619f92faa6074b5437253018d360a6297fc5d50d361d9a97ec31925f709e42138408a5f34b4c408459f883a1a6c3708883110a1eb43d1883911421d9c2cd859ea5ef0c3c1ba52f58baa1d923edc13903811b460e1816303b51b3e44d87da81cb1b3c30e86d081c7038c00680e4a5e722e422b88138f56204a3f8c7ab0fe14bc635e87290efd21d635d85f30e521df23cac79510ea1842977c88911694bb63c192eb859a4ba645a87ed91121fb2973c6bd25cb17dc3c152e38d761e0a970c13903794b7e16688830fd722bc3f552dd821a007a96dc1c303b94b662838538a5af1b843b392d5910a4b4e45188a0a5a3015406f47cf915e1f3a967c8b70fab21c43ea52cd915e22b2965c3ed07314b2645688b50f5a1e9c44f883d0ece167e2cf84eea58f108422e52c5884e0aaa961c8ad115e203a3d4c7a90f951a2e34584030b7d) (ReplayFast.packedGroup 6 0x538e22183cf08c1538601982248ddf16a429686eea5bb017496e54658e3e1c6418c9464a9bf210c29354dd821e0c8aa03c51f280d536e3d38858912f017c44b54d98c4a1c7aa6bc8050fc20a62a6ac03d24c9534e2fe92daa9a319149e954cf8006089aa66c6f10645532e01b8144a75f018c9d754c9807a193c1ab8226a98f1944020848ea98b110c99154c386a2089aa60c4df27fd52fe26c883510b14aa6322867ca4cb1914917c34f044d478618c839aa33719cc1204fd1a4ca3f448f0919b04ba48ba8f0d2651fa24aa48f08251245d4aa69328fd1245e09ac95494bd8c8a52ee333867c904320840365265896e4992a5cc84710b552de3278226a96b0c64224839aa967169c2b454b1884e4c72a57c13925b152b60af8118a957191411252978a36121a3ecc7d9090d499694b84b9255248bc134825f24c91eee3dd8498a953090c120822710120892a53c651044d5296211845d29470fdc15754a190161dfaa4fc65104494efe0848081004e4efaa35c057035601f29dfc46d28d6518295cc033044149968cd926508ce1d2495c489785aa225a886d10d0a8e4efa297c44b073514a62978528a8c30144a3053ab8ce24eaaa4ec3cf08b9526e2a39108a8ab110c22f544f809a515415f944ea93316042bc8b90a92f19c41205495850218baa49c727172152463b686b68a6714cc24751858c3a1ab2885d1852215523e2238462a91b16042bc8b9e8f6f1984a1440a38c720204014828f01461edc242548b8b5e14daa44d33d27a5521e31f867ca90b0d4c29a54838bae14daa40c5810af229f2a3fc133023151f6376946ea80f18ec24353e7a2be15248b453c7888e075a9dfc54f231944368868545221d4ece331943ca74b2b940aa8b169147228c8b8914904a645628c2c5470a9246129d1c5fb03b14cce8c0917f0e9e45b2989ce651cce16fa986c3b507822f42980d33f28dd33662fd92da915f19849c748a391464584127914c9147095c1349146912f19b4120488f96fa079459846efa6161bba446c671280d22260288cd890f34e8c9d2468b8eba1a2a43bc41d26011a8e36b86a2873f11b41cf4871821e4eca437c73d27cd21963ac93c690c717bc9df48618bba4cca10cc207043112062358480890711ac241485f874a4c4a11bc209046d12662368498902b113498647cd902a1f32416c871105920fe438886e906f21c441f480d90e220da3d0c80d0f411fce40687f28f6b20343da479d90ca1e723cfc8650f3d20a64328828906b222441a47f9912e1fe23efc8970fbd201e451880687d3228c1f44833914620ca417c8af105d1ffe45787fe898f223c26346eb911a1baa308c8790c21217643b86108b4b218c2d2485b90ba169242cc85f0b4920be42c85a4905b21842d2480790b61692263c82d098d1e7641784c687d3201c1f440018f3a00023cdc79b00011e7e3cf80008f431e840005455809a5152a16c20d28594fee3ad93faa7e3014c9f840b9838602e23bcc7590ef151ee22293248233071408c46f98eb61be2120c20f048108fe107823e899b11dc2664229841a08a2113c20d044d088e1068222844b0834112423d841e08f2247c473091d1dde3ac87768eeb1d643ba47738eb21dca191c2130645144623c85108443083411041d9838607620efc1c303bd075e0e181d68ef71d643bd52f5883e4bd29c6c063271950ee031943aa6f3019c9bc53198bc24c62a3cc3fd07ee0e62a3bc5070ac90ace0ad801e855b0ab41f782b2a6d700ac9b552fd8d021ab2404c44925f91f2e3e583e910e22022a3ac059288151ce2d48564a8e30df4204546f8cd21cc2a36c08901c14e361078395271951ae3cb8822a8d3083c1c48671047d51061079440908b228c422536b88d618dc9b5546188da51829ccc67107124e62377c6ef0b7e0454288546780ce4deaa15c1110b7d14c6298942a890f11ac243546588521022a31c38b0e690916031820f072a0912a1fc647287d517e107945ea8c3151c24c4c39841e0e2461c484f8b4a213c44b885ca8bf0e1c61c545d80c24df2a20c6712881516e33887308d071a0c2df45618ed61ab22adc5610ab514a629485be9137177429c47b991361ee2351c28f0c72134c3514805915e20141f4412d8212062c28d802b025951662138360a8af13a4a2794558cb613a424b54538dda1cca412c20f187114fe018807c8a7714ec2d4853e8f771eec41254518c824f4a3ddc88f0f76032aa27c0cd11022092a26c6412897198c33e54498b6e16c42b2434b88860e5c1f6845c86830d2c1a084088d4719fc35154478c42188c00f544586fe10222adc55b0b7d510e2ac817ea873012ca1c438d871a0e442044243841e090a40cc81900d951061c48242a73f069c9cf5435a86a1ab2a1fc6ed0ed61c6244ec2810811206644e88188adb00942b6543d8dda1cc2a1dc667275d50e6236865d0a8a1262a1bc6691142189436954358c4a1c622b6c46b0c761464243456b8ad616bc2b654338b12141c2b4536b8a36121a66cc46d093205641b18826873f19742a78498873b0e741fa839e9103223c3dd47bf800e000c0bc436391021efa1afc36307da0d7a61cc06726d506060c08cd9083a30e20c0c413081a103c622417d8302003c0be4721841a00e4110471d821a04f235bc7210c2e1c72359c6b70c2a1acaa18c4b70c1d)) (q (ReplayFast.packedGroup 6 0x16b40e381c31d66378475b8e5b2d1a0a442718473003e083c16c8e7d13020b140738dfcad1b396c14881c5038e26342698ea508e6007c1078e7d09625a2e1258daead13377c6ed8ddd05760a344c05687838a071c112820d0c32007ab42c1c5038e5a0c00f96798c4259e2b41c6230c521b224c6c1c5038e26344c7801e9c07078448649418386264c4c789410192380c2698ddaad035a04123825d1b555a0672b82511b4d59feb3f825f04a6395ab3fce6d048e3a3ab3ec10326b159ee08180dcacf3189c3644981838a071c4c0897f003d59de1468ddca9af09cc14c94d70fc24b343f596758f0a0dbc16448658bbe10a4432567386a2088a324c6490c8e14d2b38c16f02ea007ab37c5e90b92201ab36c5070b0e14dab35c27f05b959a62e295e0acb709cc060965aaccf112c2fe966582ee076ab31c61f0c261c7ab30c44b02c6075ab2fc5fd02ca0762b2ec5fd02ca076ab2dc2e72cb310fc36392ec853b112c0b981d6852f0a741f08296acaf079c5465655888e1e42b29c1fd11ad594628085770a494b3e22092cea697103c172965085bf4d2c19e42db85be0fdc16d53bd8b8a55749de565184e60a62372c2fb0dc956ee2f895baac9f1404417564d81760752a3cd47905b155e63c09529077a55e2b25c7272bbd592633d82fb2671591e39385010982172ca908780abf31c1420e869b0ec6229445387f90fce57e23e9c30f0fa558662ed9618a5d71b1c9758784ac8b1ae41159643888a0b62b20c6c724d558fe338823eac7b143c08c563b884a1e1ca715351888a4d42b1cc42526dd58de21296358f0e118ab02c5f708821cbcb02563388420f4423056318cf60bbc371562f80be08f2b16c2e904e61a740508298ac5719ec95755d5abaa2292972c44125c958a633d82fb26a60884390803d2c4f40840e490caac4b19ec17d9228ac471e24232489991321d5ab10c3cf27e54b9e21e92e6ac3f105410b83c10679587635d92c9267557ce2ea869b2be61d9a3f8c0c9059a1fc4277561b888a4c8aa6cc7870eee4dbc32394d90d6158663c3936eac2f17443b3561586a61c6a9a9c2fb26a5584e394830f10161e02b08c6f30a21583e1c38063271158361749560ac171084a8e56098e4e225497a56078ea654a43c0560582aa1e14967d2cf03a9580e031823cac03192c11155ff8652073aafed34b066d54262eb9508abf713642d18602abf30bec10b82952bef0f9c19b55f5861e0eac19b55f384e6227c45387eb0fce221c1648295049a1b7aaf8c5c30afa180aaf7c2230c9e192c3bd55ed87a21192af5c27305d20a62af4d2cd2675579e2e893bcabcb1fe43f255e387c60cdaaf0c4c109b1577e28085750aa9577617f869d2bb710d4aecc6bb0be6555244cc7ab1131575e346877aabab211c29255d384724112ae8c79f10b9573e21a8456ab9b10d4ac7c5ef2b1d572e37d92f4ab9310d43c055c787724f42a4ec44329395716a808554aaa7555437085a32aa62212372c67b0dc9570e18783ab2b09570696695bf8bd2544aadec7290ea522b628085750e4e14944568780ab771104ac755b5815256d2971c5f508824b8aadcc3b9060a115aadbc6bd0f0556d6052801eab6719ec8fb5311a6221d92424c7ab109156c63859584ab5f227c96695ad8bee544aad5c5cd0ea654143b252f988ae4be43b355a98d765552ad3d4ff09a95036a068780ab4b130426a55a38cf61d5299ad3350db956861879584ab3f08ac1b95585883256123e9c4390be2055439581d506ea200c3e9559d8cda08faacdc05f05b9566639487812a521d42acbc50b0231565612591aaab27041415755918f9a2122ac7c7270f01563644f9354ab1717d406481d4ab130aa4ac3c64b044d561619c87f92b0722943b255818cf60c1c372557f883e17543468766aafb108ca8e557b8a0e159aabcc7090ea555de09c86fb06b955d61168372aae70c3c394822d06e6200c4599512aae317e42c6860eaadf04e41fa835caadb1304277556b8ba21a64ab4c41f0ecd559e09c835caacb19ec3a8556380be007aab0c6bd2aa9557e15b8372aabb22a441f8602aab702b415755598b9a4d52aabc3530d6d55569a68782aaa720cc26c55518bf61b42aa7c69b25fe50bc14a551f8e5e0c3ca8f554d884a5472a85c44d2a15552e41e84eaaa9317ccaa3c4c12a75551634684d8aa87085415455418d8e1e0aa9fc12b220554f645892d326a954ee3c1883d09dd54e60468689099954de04881ceaa6b1ca438185f308761e04a99d32d25e954c62e687030ec953a626094e8aa5f1c0c97a552da65a1d92a95c7532a531e944595527901a22daa92c8b109fe201aa91c5010f0a548641688b6aa3f202c3c2551d888a118aa8dc44505b954663978780aa2f4b34a8954eb883a1a842e884c10e0a53ac3b455158be6544e21d95118e521e02a84c5f92a11543e20a85cb0142543609581ceaa17035c66c550389b2540c0e755098b0a183aa83c0d705b92106333823e8fe31fc442055058f4a2292a81c8350f91540642888b6a9ff203445454fd8c9e088aa7dc7a50ead53e60f08ba6a9ef13342df54f5855209f435650e38392438aa79c6470e36189435652c788860f2c96354f1807a0882a77c44103aa1e040a494ed8e460e6aa75c8a7106a53a605084d8a9cf191411154e58446088430980030481) (q (ReplayFast.packedGroup 6 0x4fca42813c9be303ac75781c5038e4e746f7c24d1cb530ae01080eb1d5e028c2b8840307e216b42dd87431d7a1d2475c8ec10c8e1bb43b5943f0e3604ec1a885370552123435947bf8e863af2351c56926f900860758eaf1bc23aac3518c2b1d4e008425b8dae80430084132826d04b2012c72d8ea11cfa00f4a208e131d7a1efc0c281af1c7603dc410c821073d1efe0258021038603dc3df8e3b073e06244104c2b89463aaa464c61d0d6121ee10d82a88fe7012c02480471d4e39f4a2f8e3a8d4707140e38819003e186475580eb1d5e12b425b8daf0b5a16ec351826d04ca1b9c7508e5b298614f2373c26d04ca3a849178e5a8d473aac0758eaf014612dc6d786e70fe63ae413682591d4239f4a2086a2903303ac757820d1cb6083c1268e7c8fe71c643b58ec08dcf07140e3862b20651a8e39e8ebc81d703ac0cd94870145066e0e281c7288d03ae0518de1033636bc31f80eb0cf90c2e1628e7c81d7100c1fc86610cce199475b8e7d05b23a9c02480eb2d1e37f404082c528ad066e43d8de081d7071c0e180e901d603746fe4193838a0fe41ff81c302f6060c0d7839881470fc420182af1192028c7598de103263a9425680351b5e00fc7098eab0336010472d82910b6a16ec13282610496122c7578ea11cfa5104a1d86671d7a15a471d82430a922d04636812b079a30fa0c9c0a31bc23acc46481930522396c01e868a832716b42de847b09c6028c6f08eb309a623241f88403055e064c019803d1b5e1a8c750826d1d5e12d4709847b0b5a16ec1858eaa8d471a8c709847b06a21b9c61d46a39c2611ec2d685bb1d7214f435141938b5a16f423d84e30146378475984d3119200841f88403055e396c43d8daf008620640c9813b06a631743bd87f31d7120666d78e5b04c23a820c9c4d30c72064c0c281a71c76011c07b88190909064e26981c317622cec0a0824b1cfa583c71d814d0326317c2c38eaa90f700c4345c1c91c25028e46480a31bde1a2c6e3803103923892345c0a30d1609ac78c468b84ba39c4322825129763a4a051c8c907e2100c15785bd0b5a028c345887b006a00c427180771be230ac25c825f1dc537c614784d3154a0724077967d1be921ee46480a30d1616f42d68df108f6134c271887a9be330ac7958db690f7232405183f108060abc345828f10f636740778107154921ee0e18bb1038e037c27d887a9bcb07246cf498d84be12d46e1498b83923862345cd990066377412f84b91bd50c2e29b851b18b9028e051830b04d637ac3308deb04ba4aa46ee40a38616232434580a304d63814b4782d51283094474740a384d6028c771804110ff097473640a381f2028a43dc1e718c11a2e12e868a8fe71c0c63146e78b5a16ec095812118ba2cec2ca85368d171a2c035968129a20c2a351c51f18b91a2e133830b0cc24aa434540a389a6028a345ce5f288239dc25a94511cd21cfc73a44a987fe16eca20967a86172324004800b07e2100c15785bd0b6a0fe42d683ff0b761a2c4c682d91be2097413582670d460c2c7398f1d09523b4a351c3ff0b7637746f58de50953191433394412d090c2e2d685bd119216d42dd868b08060fe44c682d91be2097413582671c52138c010800900160fc415780f90dce21ec18584d3094a3b72185c28f0b6a16ec552830b1d8a3b74a2f944126f612a42b4430b851e070c5d886d70d4621fc3f9830a90f739b401e81c91c411b9e37389411dc51b9e32d846d051e19fc33396771cbe3b1432286390d46134c317887b13161b9c3ca56778cce0ffc2dd943b288259dc32296858c5e59eeb3986f8acef16d424885bb0ade398c71a8e7709a6153c62f4e29808212bc7364df1919238a46f8847b18563cae12f84af1b8537c67148d99051e0fc420182af11920fe44c682dd1be21b5c2de85ad038e070c2718db70d46134c43f8bb10fe6037c185c2b501d207941854e2988060fe44c682dd0206071c0e1840307f2263406f82dc9be337c46e580311c5130ae6158041006a369a615cdb70066398a3dfc3870f7d26364c68c2b1e56369cb40826b0482199c7364f2b98562634b40825d04be09043338dc2985726346158ddd04be091c6f58eeb1bbd316e0e381c32cf530ae2d685bd119200d427183f108060abc4c68f2b2cee00d46158c5b1cc530ae01a825f048e30ac2698ee31dd63a12795ce7304be091c795498d919200f44c68df11c5307247144f2b9d2a3c74775c667048126362d685bd038e07149ce84e3119200cc1f88403055e26346cc82511bbe0904333826b1bd52636147898d18b7134c615cc2b0d8e316a4c6cdb704a23a14120866704d63b8a4a0c4d30c7221f6351887d103e1212464c3f108060abcb43968507e2100c15781c507f2071cb4696892cee26344a082dd05b2083c00f88c91dd637c436b899e9dd7134c77548c9acee37bc73880991192040c12e8dc6928359dc0e281c71302250479582bd1d26083c00f8621048125064c081c70386039c0e281c71c0e083c00f847312813bae239899f0dae3baab3bd6912cee37bab44d68d2d0a0fc420182af0b7a07141fc85ad038e138c239801f041e0b64b478e0713025a44b448deead230a2c1478e709c0f381c15f82bb1d29381e2de85b50b5a16ec6fd82bd1c0d5a3e0e381c301cd5a36b4283f108060abc2de81c507f2) (ReplayFast.packedGroup 6 0x36ec2da83f907fe16ec6e983a10ade153c1b88c8a80d300840348dbb00ca368c6d780671b560aec1fc80bb08060b5c6ee4069804201a40318da318b636fc05d8d991b5e064c1f883f90386041c0e9898d0392369c6cf8dd708ba36cc22a8a8c9bbb02ec0c981c3020e074c543406998b636fc24880bb1b5e008420183f91b560b5c03482bb1b32064c0e18107150e07240f08d9f035229ba62dc0bb1b3236bc0c980210006041c62d80631b565a04129824f0392370c6d992651b3d316e2b884910b6a16ec0e18da30ace074c2a38a94832700840c98de101ee03b46d780551bf9064e07e80fb01ea366402a8dda8043064c2588020985b079c4a349b3838623140f288da8f5f078453640ef83ca2a12010ce03004226cc0c987af006200cc077802104be377c6ee47af9c06064c01081c5038e070c00f86190f5e01f462d8303185a078c4ac4c5b80fa070c462861903ca30b446d47af81de00840e381c5003e09a430c81930146100c1f883f9038612dc3d784fb00f60aa4113868b18b611743df8de783c207dc0fc8bf898b716b42dd8467069e14d462d81c3039237a49e4851b03ce25a262dce1d0e9238aa345cde70d163b12616c19b07e20fe4991949d044e090cb3f47af8c4e186427b86b081df064c61687af01dd30b6701802113670834107967e81df380c6f581930042028c4d9967d1c0a03bc0e283f107f2071c0e48e210062007c30c8c2d11fa01f418281b108ba236a616c0310d0207142d685bb00f604fc09e84f7096e14d438b86ac9367380c0c98021014626cc62d8e031e3a008420183f905ba381415f8c2c98b759f40c94c2d9c063c746f581930042100c1f88c5b233609047028ef5033613a401982a91cda0a2c61649b39e3a3b8c20181c507f216b42dd81c71d1e0b6415e967f049e192c01982271d9a007c233834f1e4214f4710851f1365380e25c81929bbf07247074c2b806205124c5c0332d0d20660f38a0e8f5f07140e38473006a007a351c93703c225c2345c34f1315196e1068033003d12a60e18e03127d064e25481931032370c01085b50b76128c12882671cea3a3c766867328be1a8a254c1931032370c0108deb0952100c0e283f9038e3bd461582d90cb64e7443f465b9e3a3bd432d8dc301f2008c25e804b038a070c12e82671cea39b47668f251bae38840ca806d0f5e4f3c345839f0a82391c1c381829baf071401e834f036a04f26dbc2671d9930ae0c9881909523c740108deb038e070c61580e71c09206625480210146100c1f8863f10320aa46eb867d1b96071c0e2939d08060fe433386650cc6066c6d582d9007a0af425a8d9f1ba636ec6db85b50b5a16ec6df85650a6e146c2a28cb09baf00846eb84a91d4a199c3328dde9d4b00846eb840309520fe416e84a50482377e1288ddf1d2a3a1c6158dfa9baf028c31f84a9038e100c1fc81c301ce2506a5d82d8903312a425789411032375a749cc5703ce2eba6e7c3f107f2117240cc4f509ee373c40c4e5f9cbe39cc55182e915e539ce17282f3155d397e54e8e5f15852066010881908060fe416e8e731dd6381a73bd3850d5d39ce0e18ac103ce2a1a72fc2ff156d375e0518c2f8c7e1ac430e867c928312a46cc80a30c7e00840e281c712821abc35986270c52187400f8c2f1bae36ac12796812ce636ca6ebc0210952028c31f89410d661abc30e840307f2375a617c40307f230bc6ebcdcf05ba09026e7c4f726b130be6e5840307f236ac16c82bd2d1e367407796811b9e36dc2d685bb007a367c29e851f09ee2af24a0cdb71b9618fc20183f90b5a16ec4a094bb1b560b6415e8dd72ce653546e78d9f0a7a147c61782fb1969375e6eb876b07e20ffca739687007a0d724a0c63f0cfa199cb4044a99ce6028c4a081930042370c340825104ba099c7478e6d1d9a083c336864b2d0e12a4005862e9283028c0c980211cbe39cc9c7866d128139d612882671d1e51047664e73915e028a72fc19301460fc420182a91b861984325867c8327008413581929bcb02845a2481981e603e46ed4193832620642518dbe8327375c01081931b9636ec1298dab041e1b6440c80211b3230ac6ce8dbf26b2183427b8de51b32100c0e283f1038e02840e48d9f1cbe31e453082a9007a007a72fc3f107f2070c0ff81f903ce2fec59981b508b937960e18c0703ce35ba615c08101de13a4a2741938146375c6158db7103236fc6cc80210d02071c0e184a31b76195c7148dd31cbe379407394291b3a19b4026839f0932368c2a081929bcb3794029804d1b560b546ce4de5838a070c1cf84991b4615040bd81a91bc9397e014863710464db4242825f0e7a133c6d38dcf0c961582714c669271d30ae01081c5038e38a240cc021038a071c40c8c2b1b6e38a69ce8e1984be369a615c26b004120662b88021014611ec3a787490e8609ac2d685bb1b66373c6eb8dd30c8e50fc376876b2c2a14da345c04b093103ae34093e2804303ac75780210d161d3c75047bf8386242c0f2891e8d1737843df881903621a2a40cc0eb004230ac2b881c5038e37c440c801e9be311cc23a84bc8f7f00840758eaf038a070c6f8817907161efa6f8c021038a071c71d8c2b1c3211cc6f8801f041e39f270cc571038a16b42dd81c71d4a37d470985370a36062c4948927003d37d60e285ad0b76)))) (q (q (ReplayFast.packedGroup 6 0x201a1bbc37907c60dda6dbc10f299914ce01f85329b67015c08681a502fd36be6d78db304d609648324db3a0da09448334daf9eae3d641298f609b473d5c1238f549b33417c832824b1eb116d60e281c70b6926ce3239434931b1dac440c60d0f1121fe35d8c888fe701740c147b583ca34f23d9c03b0979196e32d89b28df302b435646e78256048c53845b5841a00e400f430b80064d62066c0a300470c2c02d8d9f019a262c01080670616016c066898b004226346cf805f00c6100c2da83f90b761b9c1358ef51c8e381437c80231b320b7478e856f1e4a0afc6fa46f99dea13a437c8f1c8dcf0c2c02d8d9f019a262c010805f00c63a9c6fe86e709d23adc37cc66d271d03360668eaf04ca396a066c26b10fd016e185805b00d236bc6e1898b1c31008e340830b07fe16ec6cf866d131a4ebc373826b04ba3bd47028e471cda012c079864b131600846f580130006008c04093e3044e0d3c1a88e210df20624a3482b5019a22043d9806c8dcf0c2c4c68e3b1d4e3abc3f982650cae396c24b864b131620ac01081931bc21ed4001802300da1b9c0c48e12931b2634136826b1d4126366db8eae86170c2c345c63f28950c2e345805b1b8e262c034802100c6019402e88af1b6626341858ea704a23a1a4c6cdfd04a237ea185c02100ba0fe4031840305ae064c274898d1c0e0c2a4c6c10715751a2e02d8dc7131601a43458e3b04a2368c71c468b896a521c1ff83f90cce0e842da8dc70c7e262c0108003044e016c034898d06a253541d185bb0cca15bc30e94ab0b5a14e46dd8ddb07a2375c98c94c71bd209447538e130d163aaa6edc1bb07b1375e3c484f50d5936ee6e3805b131601a4a4386671b7526366eb898d1cf9375e12882551d41262e01c898a9b8f016c40c8da38cce521a6ccc40307f251a4acd944090335a0473e968b1cb519660768d9883d703c407b8dda833705ac0de4109834a01f202dc10908060fe40e181eb1032015402c82d700b601bc0cd8e3d1d42380474080f503a60aec543419b9032016c037810907fe0fe40f58059072e015400183f108ba37dc70781c303a6066c32c819283372a341d68a8a80b7206402d805900aa0fe408483f108ba37bc6eb84b91b46066c6e384e91d2a095c78e419b9d9a066c7504e0f9bf6093c6fe4def87f2206402a840300b24fda4c5c64b054e089240cc021005e262c0e281c71032007c10784b91bdd206601083f902120fc422e865b020a26ca3dfc1e51031196e0e1865a83d70fe408483f108ba07140e38057004200bc4c584b91bde083c9c6801f03d601ec32c41eb88ea015c0e285b50b76070c0bd87bf0aca162c70681ed03d6283a706c1c31c0725640ff89709bf3078c4b84df79c72093c71d4dc79d0e093c753419b84d2094c74041099b8e37dc084820f038a071c0e1807b00f2066c00f8243079e26cc32dc1e303f6256232cc4e127f9042608484ab1bee042423a865b1bdd04266fb967d1bee371c08480790336521a084cdf71b8e06ac0db81b1030a12c4084898b004104262de85b50b5a16ec7018e351bf239b49898e0f1cd2395c08481d30a8e19644444e038b7616b429b85b50ace398c7258e031d1e38e47438e110cae04240e985471111380e0e18e251c06093470e8e470a36074c2a38c149bef01cc6e3c40307f216b42dd8dc71cea015402c805b00ae0b5c71c8e3b1bee390c12982470576391c71a88af29aa119c72684b31c1a393c29e84e91c82147c6534e75804200bc082807c93170a9c4c54e7183c22a426e3cdc7000600bc0104e65a8024f2a731ce05049a37ea725cf05049a3a2a6fac54f195137beb3f8eaf1bde39f26d1cda31bf9371e6fa810500e20082345cdc70d1537d625881490b6a16b42dd807d096e12e4253804500aa01642b38df50a6e37a4725864b044a0a9c7318ee31c423bd46e38f049cc7082432c82531bfa37847558ea7277e384a725c5bb0b5a14dc2da81490ace380c70e8e251b8e39a41268f049c4b3bd41268e649c3b398c1268ee29c0738841268e0e9bd316ec2d685370b6a05242b38e8b1d0e3a147088dc78a8e146c0c58b988147380c6e384a71df212e478c8657096e3c240e281c30146205c9e794610e86392c799874f00ae3b441c581ab02f1028e7018dc709723c6425b8f091cea3b9c0518e710c7a00b40e28487252e144c7128031027e06c46f44e03814639c412e8eb28147380c00180390145380e7018f19096a3c2474e8645044e0d4476887471c393a767018f190972371c2528ef91cea3b9c25a8f090c8a3cbc2b68817279e50e470ed44b1e65380e70e8dc7096e3c247018e1d1b8e12dc78484671bd139d62588dc7095e3c6470ec26b1d65380e3a48f2e9bd31d3c7684ddf953e02845654ddd88060fc40e380b3016a00e4155465b838a071c32d4dd78386375c5f981e116ed375e0fb81e51655374e0f38bf09b97078454b4dbf8baa55a26ddcec104a23a726d9ceb704a23a526d5c91b03c225526d3c0672335368e70282531bf5367e6cf8e7d04d63a3a6cfc25104b23aba4c6c2671d0101a601080031b5e01a46ce805f1b3e0fc4201898d055e52acb40498d9b3e00840348d9d00c2017c6d5805d1b5e100c1fc863f1b46372c16c82bd289626326d1c8af1b3f00840348d9d00be316e6d58daf04a6370a4c6cda31b56) (ReplayFast.packedGroup 6 0xb2ab7dd315265a563ab7cc6410cfa187c38d56f784e20fa2994c64505591f4699487d0aa2f545c98a56f58cce3a92ad8c5d5025656c20c5c30f116222cc3fb88030f4a0ce41ba818b0ea55bce018813cade3184c38d56ef8baa5bb6a9e95acadd721d46a354a782260c8a020c041294d5ba6320871aadcf5b9c66583b91a155b9e1d383ad19a91f1e3e38338adcb001c007807cadc71754ac256e1855e0aacb6fc039296d5b762538566adb7005c00480b2adb300e401b8358aac71ca4ab156d7812e315ab6ac43526755b4e2078294ada335646a3867b0d7648a4457923685334d9c14c56cf800604fab66c35d007a0d6ab65c2dd05b2017c9fc56c998f25b1462756c788521c5c2ef877aad8b19ec72156c38e524ce29c0c48d02764e02b5fc5dd09c616dc29e4a6194c21aec51b4eeb9dd65afa9fbd6a700660d62775ceeb27ed5b0630f867cad7f3bac68556bd88424fcab5dc6a11add5ae62ce85549ceb39d462b83011ab14b4616c82db04fe4b42b5bc14f02963072b5ac6250c3a1cdab59c5870a0e5ac62449380ad5f1e3c90056ad8422083c16c56ab910e1b7ab54d1f922b20a4480d56a786b25a44112429ba85e0a6ab52d33b181d5a8e3978784913b1d7444e56a18a0e161cb4fc5dd091214d2b40d68105b505ce0b9816d003d5a76b4c806305ad545e44f85f32a2d3a863ad8ea0ad370be41838c78ad330b7416b866d04854e6e2ee939aad2f000c0704d858afe3612b4ac6ed26861c62b49c5070b0e14e22bbc5ef0e5e37ac2bb8501029e5712b48c3590c9e0d72b47c44b0731396e18c8e5a9d8b0d6c3258ec4aba300c409f55abab560d6a1b7c43f0fd60dba11ac1772a3108ce11a82332ba10b0e21b92cd0ffe0b0c402568d8bfa077ab45c43f059b1af416656898bfa05dc0ef56878cde1ccab42c72b0a0215d40aa8554ad0319c4399567f888e4c8ab3ec2632355511ea23839aacf73e547c082631f3159de2dc85ab0a6d59ce8328d80acb717cc6a34e7d9cfa076ab0cc79110c9554e17a843f0d7a554ab0bc79126dd57de18183071ab15656afb91612b2a3ea2afbd5f704b209948a3553b8be654eaae9c1672ba558561fe83450555583e1e283c916f9117ea0a845eac1b1d642138e6d055616b41a8877aabf310dc97854c39f6646d4125916a867f109c19f94c2abef3e0c1268f92abd3123ca63803b05514efe213821b277d56de2238460ab67109c38a86a70ee956ae1fa8460a85b198ca168732ab530bb41838cbcab37099c135825123755666397814f1ef955a635d8d469f9b3f3412f8f90aac71c9c695554f887657a2aa0cfa31f66094c7e6551986320e5aa68c3072b65530e1508408a963076c02e92daa943227ca4fd2cd1bd5525e017807ca92b10fc94b54859d4636d41348dc49d4736c4751826d1d61515e39591fe86cf1c641ad42c186ce0b02950d2a11f45513e2cc92a4a88f19c402f8240a87f22dc6fa5435887e563aa16c6170cf91b8e3638d8086d74bd43a586e2858310dc1b582c129414a5e36385f3252e4ba43c25429a52e4ba4832540780ae05fa9fbc3b716f94f2e4018376a77f00bc15453ab888e11729cec059292d4e1616e82d70cda4dee02c8242a62717bc72052fb889a4bea983c577260d4a5e3639296a60b052c1ba52a9ac7e4de411e80630ad54a867c8824d1f994a5e06082cea4cb053c3978376a4a7104c3b2519b8e52313a161c2c30efd41b61e6819aa0cf16a42b350658be6550282fc05500ba06ea82cc1af03b53abe1098eaea0671a34a584f598eba09f4204436f86de0b22159c16105653d5e0ad959685870f9c16183729eab4b4c3b34f33838a0c6c97d4f2f8b1e06fa795c571037d3b4606d8ed09e4b08b48d74f218e0615fcad54e63abce53fc7314f1d84364ffa78cd2db01063a52784c06304813c1638c835c9df31c641af4ef5813220d4af04eeb878e0ec45b74e638ba21a847314ee7ace2076a771c2f1061232f276ec3b117d53a9e1fe83ef08063a9a769cb9d02aa2cc2768c0d9003d3b365b78d2b029a2faa762c35b06ba3b0601e82249d7b2974530862e9d671a6c6304eaf8636007a739c1391ce53aae16c8ea505b93a9e98f949508113a9602f82429d430c742044e9d8c2e184c39b4e6d884e39b274ac1db25b601740704e8f802a05fa270c4e109f93a2e11691b49d0f016411e4e8584f2109c066930505513a061f382c89cfb05241ba4e7586120bf463c4e738912165429d4e6d855639a619f84089cc7026caf04e5b8896102272bc6992606393e34c96169c9b04e429d452f863214ba725c43f2c191bbe2db86ee9c8f107caa74e4388765662720c43f2b6d37862f28de09c7b0bc47394e3b8be6596a71cc3c12bf138d60159296898f11bc263479d88de1e726fac5f71be937ae21d8dea9c4b193cb394e1d8056501a70cc5592755384e3228226873f01441cf4e11888e33626dbd2a10e7a1d143a19252902b070c40a4347868e36da299c64d0a65383e020949e9c0f1094b0c4e05808250b2700c4472cb937f6afb82929bf717ec2c9860e9bef17a4ad44df588821e026f7c42902721c5c1ae4deb8bde54621b7d2cd0efe0dbc4024de985e64f426f0c573260d169626085cb0b49376e0b1844b072d375e16c82dd0106558a6e3c4132a61370e2a290589b771aac3bc43798a96)) (q (ReplayFast.packedGroup 6 0x53f4b00877286d7044c14bc6f5064508060fd82011ab20dac14b8dbb1a7a10ac3cc977f0132174c3bc8d0b08761fbc2268d472cba17cc35d84c11aa65a8c4588833100e1364280868d1a9e39d62ef936e8fdf0804b3947a1882e1e823bcd6610da202ec2d385e326de351c34686bb2bc24134ab64297840239d41b587992efe5b5c14b844d2cba354c3bc96ae8f43173ca86477998ae1de4214902b19a91de636885a72da24dba14bc20118ae106cb6b977f0f3239d46ac836b193210fc13982971a161fbc3bc83eb2cba354c21487a119a91fbe13986bd29ae57ac2f787e11aa61facb2f80bb05991de6346869d0ef234f214bcd5919321af421f81632cc2599c36880bb1aa6178c16680e51a8e1fbc88e92eb106e153c278420186d61094100901329c60a5cabe970d210a55f4ad4842529c65e24bc886bd0e5257e445988b510061fb4740c22d076a3a04aba5297847a3a1c03181b8852f0dac212901304024214a8e8425252e4b54a7197912f120bd435e8296a5ab1a3434e877903c6301294bc1e3177142161b58425291d404e1b5842528210a5e9a695f884030dac212820129c634c421d846507460f4439482972afa32f4ad4822d252e360244bc5df0a690a5e67e84252d365794bbc8c79082a109410094e31a620c3c07493d51c02025c39a9013016a178414b877884031094a47820086d74214bbf81fb210a225c226836b2dfe1e64b2e95f71aa64b54b57cd0b0e5e1cd491e52d5879a4b5466a4897a10a5bfc44b90852ce73264b9a9772ab1b5db4ac6542988ae59cc407436ba10a0dac0fd8d5a912f0c24bb9436ba10a5dfc0fd836b2e421134b2e9719210a351c6a995f7112e342c3979340912f1aec0b196612d5e48dc44b91b5073a095c391933886d707ec842942919325cd4b8c8d0b01ca5bf435e95f9116222d4969888706d550a60fd90852e42058c36885e308965c6464c8d472e6a10fc7209429116208ac969951925ea1c1466a577f83f6078c5fc55478be61aecaa35721a10a1e62b8cd0852dff07ec6ac5085a10a108cabe846507465bfc65f843f2e523094bbf85f729c60f44699957319fd5bfe23290852afa5c84bc997950746502cbc4979107a21af4176978f045a5c64b7f5795879e502abc9d729210954a6a948754ae3302f497296c9a5d20b2a842d721210a5c6423283a3079e0f44b6481e318495b26bc98bb9188217dcb6457939c725e3abc8c1e317d556bead79558af1f078c5ee578d8e8a1b7abc4c1e317955c668429721088e3804b19978908ca1cd4b8c8c7b19fe34cc39482170cf64694a7392b4ae330e8cb8c8c4118e617bcb64c7052d915c66b4d869b1c72332c21d97188f4309cc3d0578ba9424bfabc4d0852f0b0f3c2325085a10a502abc0c155024d5dfe5d281e9184942168429720a2f31c9c99c429985322212842d69b2f025e1434d90852efe5e241e59178aeff5e0471c9784a2f35dfc21d95d903ea2e4a842d785083a1a6cb4d844708c21084bc4821722f20efc5c985d521095e260fa8b62af0f227c97f578583ea2d0abc0c1f517495dfe0fa8b6eae435e04211957d2efe538cb9097852bda33f2bc2cc230bee32f46989783874e10fcab95721888e3804b904ee78bfa3b9abc0d77f18f25a6c07493d5088e025cb19902b19f95c86b198cfd1b2e538c698932b2e415dfe0fa8ba2a5ab351c6ad86bb262a4b5498b577d84b246d2b7fd6ff2eda227ab39d2cd2ce55dee21d96a2aef3085c63c56bfa9e25afabbbc70319e145e6933960122f140ae10b902aabcb53f4b008774852f1ddc34686fb052e579419b5775858a46d2bb3c4512ecd5dce0729731246d5dc60a4885eaedf104c3b3576d88325cf2bb5c727254959460929650aed309cc20a83e8a60b0c3c1d493048ed310643b456bb82360ce2195d36707d20cac14a52fda67a4bf2759ceb31ae231ec34e8d969d675aec34c8eb2ad775aec63c4dbb885636eabb3d71f078e2d8abb2c42b08115d8e2ee848909c55d8632586acaebf005400780e0aebb123402157518d1a5d42a7fd4ff2bc15d6e1d483748a13142439b57598e123632378c6f10e355d5e01b813caeab1bdc2878322aea710ac35596e126315d46b708774ae9f0c3c19b574d88765a8c397814f281d5d2eb2e8734ae93113431186290d925ab2ba3c015000e02caba2c0150165561638585cd024a5612ba1d34706695d062f785f31af55cfe3c4957cad4717bcb51573d861e5c92b9dc5890a715ce620c8e4eae6f039491b57359dc60bd46ac47c782561f1ab98d731197a5cce35d8caaae631af4371572f805e02cab96c14f024d5cae18f839aadef024410a88b12dee0aa2b94c4472e4f108c23157258e520b0ab91c5fd28655c866f58d90ae3f0ef41e18b7cae3b1a3437d877aae37177c3bb5719abb233a237fc6ff0e0e1842b8bc12b0e120ce2b8ac6650c5d0b3e37d82ceae270fb41cd5711a59a3902b44c44b2d115c3e37696630e655c3621f843b19195c2e05d82d68f4310dc35e85ef2a3d0a4e1f383270525049e21d872f281e37aa08ec11d024e1e8273bc6471ced511eb308163288e376ab80c2a90c965c02b84c23905ad3bd677a88a6ae0f0c7c204570584f24c74b81c2ab0072384a815d02b0e4245aab80c033044d5bfe98a8bdcadfb1af493642cf842a0cda165c2cf07ca) (q (ReplayFast.packedGroup 6 0x5fbc79458179bb2096474f57ef8e463a6c76997eea45f00f491757eb9da63c3abebc4831e0e502c7944f318e465facbf74e9b9e521cf479d4483896a605c3228e9b302a120c7708f0f1e62387ca6a87411d953cc632e804b1c3a205c9e787270931120e74d873f302e3a6c25a87230c8a60543a3943910464db47768ed50906535428d8e2c89070094beb84831e62133cc09581994aa0c1c4774e9b8c8a512c32298171d7e19f433382511d353cc67988f0b0e7e3f42c0ac75b0eb25324c0a58178972605aac9c40507e6564ac0bc645302e374433e84b50cc6370439f8dd4b02f19143ad8759299212d4c0ad6770e31604e3ae87590d596046781940b8c1a1d643c44dcba8165c346e58a7e8f331e64c07d78f14fe07dc578580d880a0fcc11082270c960abab8ac20d0c8a5c52bffd7ff30173b543a48ecaaf671d743ad84752f651ce61f983fb0c1a117439c58098eb619c41ca873aa8b71d6ca2d56878eb65a1a779c7491de5601e77f873d1e013b4e3ad87591da522063ad875911023b4c75d48818eb21d2475688811d85601603080e09da70d447694ded9c4607246f658038e4e3cfa967c5f7259d5c563ae875b08ea5c52c00c10d035205fabffc74f0e963c3abf5c75911025faabfec75d27d95fee3938c8a93d71c9c4f557f987f61d64bfbc45d0f155fd62b38734afe7595cbbf8a9703ca2bc2447d795111e5fc60f081f717f15fbe76d87451e7d5f8ebf297e31d955fb63a78ef2afd71d143a18ecaafd3184c39857e78eba1d6c10684730ca218babf2c74f0e863b62bf1c7451e2526364c68ef08c6b18dc31a8eecafc313d4a6357cf884a5f3abe8c5d72fa15f7e2df800d09994036146900cafbb5f7458f86a115fd5f7634e869b16015f6e55782f715e55f662fd844703b55f5e0128639090d5b7e1a896dea7d7197c9f5487d89a600a443e4219805a0862beac8b125a636fabbcd77919f9359e35d8b9698e331c43508d66a57717e4abd527ba4f64aea6f2cde517153e6ebea8f8b1f7209247cd57d5afaa098412a914eafab45cc12591bcafa7099c1309162ad9f003cb67445f8846117a94cc0ad055949ee94c851924f556ae21095aaafa314d42d7860e9dcf111c77357cf8f0e1dda96cc5d70b0a4b629b2c5d50c064d9497a46838c921ab43ae8682ae5b0c3cb96556787a2588a929c319079a559a44ac89524a55f36211949caf97221c43657c985fe115abe3c3bd2d715f163c88dba901709cc4058e40abab556438595d483ab11040ea54cf847e08f430994ceaf87088411180030c26090ab42c5f12d095aee21c96baae8317a4ba04f5782623d5a832c43f20c937ee2eb8dfaaf831904a5d57bf8806033434683f1055d53be2fb94eea9b3176ca6c4dd7ad5a375a6fec4151bf922b62f788acaa3f10eca8f56138876584aabcc4352af13ede21d8c869f0f3e1c7db490b83ce07e448557bd83f22c92b6bc5812dad3d562098f54af77003400180b6a95b04bca5657b9845a46cabdbc64d091d5ed6006800301615ece339862eaf634e342b257af88521deabd6c3f507d60d6abd5c111027d5e8e10697a29e3b109c1558f1d055d521617596b89d475214751547f8a1651fabd4c50b03051c4618e87109cb7070c72d57a7807614eaa42d48504ce09ac767577388f218ac31087330ac93e5e7cb9772af4b11e431586210e6615babd1c211055552b628794acaf4305aca8c579f8c8219141ad540d8292159a1bdc43b281a0deabced4c706b55e6e3959138ae1b079c300940b03f229aab0ac5790afa3052acdc4272c293ede8af91a904963e9a7cbd59b1f2e094c1348f949f2f566c7cc824f1f6d3e1eb868f97048e3e1ab86c25d04a2452a122c2450ac902ae055801ea8ff0c6ca3f54ad863652b29fdc1e703fe5c32388c71127f55e6609c813b00f95e5e707853706ae14d26e9c1ff1ba55e560f381ff03f22c9a734c31b06c12e662c085790afa2e621a4c3491cd15e4e0fe8ad8af2306ec1a781beacf75e44bca9793049a0994b3d5795af2209b412b967aaf273e1412c9148af235e44bc9824904c259eabc9d1bb04963edabc8d171229a09547c4578f8c0207fc3cc81f914e95dde1fe83ef06c15dcebb991a7235609b47c95773aee63ea412b8fa4aee7096412a91f6aedb15e42be8d4caecf05942c78566aeb3017402f9518acaf07f40ff9656ae6b187c309871886cf08341098366ae4316042be8b2c86cf18b430d8366ae3f407c148915eadc71604b715719886e55d2b86c57917ed5bf62be8c00adc715f45bc56d78af22d02b48c35d0dda3c16b488f049d1f003474756d1801e000c0a256bb8be205540ea56b9886a4bccac756b78c56186438f47e3abd61f8c72056a385c65a8ab57d6b926a95aaeb5588b4ad4709cc164569b842e0bec855569785de0bec6195573874e55caaf9c6bd083657cab39c21705f645aaafbcbb903c22d0aa11d3d30cc2508aad4ce41265a393aa86c7052dc5535e9968766a91f1becb5d54118d7e41ba9a6c30f2ed10df6204837d05ad3b3610b9174871f0e3c7664ed38c9e1c6a3f9c7f32eb233fa3f9c7052eed1dce3b987f2871f5adc769436b871e0daa975d71f2ece335296ac1fb141542160fd8a0e805f00bc9ff502b800a5a5a809c1ab03b51fbe002800301bd1de6b7294068ee7005400780dc8deb) (ReplayFast.packedGroup 6 0x23f40f7897903863a8a32dc8e909f6196c35d89588cb7176c3ac847708f2280c472865b03de16fc2fd896292b3189c31086c90bb61d6427d88e9002611dc23c80190cb616fc72885fb01be425c75688db140602fc4ac48e991d23aa42324ee9a4c64a9c3a79294931f263c51486a1133d263e34c869b131d3b9626086bb08823b8605f953a9d5323a4754845d07f20fec7284ea987e20fcc72848e988ea004c0058473097a13ec27a88e900f9292e18795b094430c3cbc048e987a20f3c0d581b11d525adc1368a4b0e6a5adc009862104861864005822708ea23a451085751b123b7c886917e9dbf097c12391cc9b1336249054a218c4e186435689cf30322884384922c949711d423c8a1f8bf2159a474c6270c321ab450f88e91496293c183867b0d32488276ac1e311e93b4e22394d29d8f0fdc22e4ebf888a4f7275dd7cd27153ad681c81c921c93ab60fd81e511893aa6239847929053a8e2fd85be9d331134b2e46a392161a8a746c28b20853a26527870913b5296631386210c3218ac75e8a250d32299244bc47308f2225a52ac51f0666272a510ca2114aa1a6452c4e83889a4b6a728c47708f2181c30585be9c930f34bd04e3fa59a419271ac5d52b4e36fa711c8870db9387622681da9c37419451b4e198be628da701c70326c937b621084629b7b11d423984790a7614dc37d85a70ea21d5c391857b0aca294a6dcc5e70bca28ca522c5791489366e2c089289b1348742a7911a87070e0ca3846858d021a1416e48c98c262322440c1ab280d2086023882090fb17ec30747bd81fa03d47af47958e2e494a39cc41d0d36171c3b346e9aaa25d2a367c745250519fe9b486028ca3119422e84250f11193e3df8e0289bf1a04a0486ac895b0bbcab0402d805a121a136c5db2f9d019e033804109be0d4413684af09625f9c1f983fb0eb2193cbfb84ac8c9f3b3c6da97e50ce2096474144ad8e9e3ca2136c4df095a019c02083511d9612c42578dc104da3c1a26fc4ad00ce19442d587590b72193c91785392fc2137c3c48f1689bf019c256864f0ca248bc2d585b90a725f8425794c709be37b43ac87490f123cea327c4ad00ce12bc327980b1d9d193e03384af095a19fc256864e8cff1d2c2418f0e8cc337546e085451b79193e3278f228cab3c8c767864f8e9a3c1a256c4ad00cd18d677d85451fa118ce7548ebf0a8a3ab2096c7471e4d019e096863300ce18d43678ef68c6b5c5425c8dbc80cf18cc31a812d00ce3b7c77b846b0c72191432794d51da6386c77f8e1d102e19f432a86610cc6199c77e8f011d1219fc37482090f29193e0968ec9025a099c75440678c665c54758806b1d4609440338e908c6718cc32787388213015c0844739825a1ce43de8dbd1d9212dcbf647bd8eba1ef239cc75d0e721ef625393ed1b991ce6769812d1b7a3bfc25b8ef28c9f193c096806b0cee604425e464f8c66193c76997fd1e6a3cdca0587491e19193e33b806b1d4518ce33b86330c9e2204751464f825a129c75446338c9e129c319826b1b71019e2d985b90ce62094033945f07124df425185688c67193c31a863310fa1ce41358d9b2dbe374439e8dd504a630e46d647398cee3a8a327c12d04d2094c1358ec91d121ce46de4635825a18d43278efa8e7351d423398068c9f1d6432784f50f123c0a31ac20d2e2a18d478d864b2f663ac474882510d9f129c6e24635841a1b3cbd9864b094e18d2367c6cf1cfe09642538db08d9f094c13584a71b59193e3ae87592ec1120e3a48e3e825b120c3278571092204b425e46359b9209ac75a412d8c9e15c4bf5864f0ae2120c2d585b90a6a18d47728f23025a1d34767412d8a3218ec2b884910b661d642dc8e191c4638d440b881d279e1ef436785671c92151c09687051b111b3e01984050b660fec36781ab28d63a44081810527d613ec96d980d0a8205f41e5888e8c6b193c2b885b90b5614d4019840507f6195c31a87391dda3a34a308e511d8e1b3c75d8e989d8f1ce471f864e9d1b208c9b68e351c5a386471fc74f1da93866917834f3036192cac994f08e731d2432746cf80b251ac1c381032d323a1a327c6cf0c9e5f5c39c874b1d951ce6beb864f0d9e1ce470c44e589ca20ba39cc6cf0e7138663a58eda8c9f193cbeb498daa0a4bd2327c64f0c6e18cc31a8ee1131a3ba2327d7ef1e26532432786570d9e3cc43ad87591d1a3b647638e1700561c642898487102e4f3c78f8e1928b638fc2a0805109313c7e7418259096e36d2746c26d04ae3a3425b8dac9d1b193c3ad8759096e375438c858728b51b3e7468ed30d9e3c4ea058f3a9d77094c75d46cf9d1a3cc4367940b1e7d1b3e74684830eb6502c78986cf27e21ccc1c48f1ea7e319c4746848328163c4c3678f1f9d1a502c25b98168d9f3b947118e1d102e1b3c9e7981f0caa19c43348e911e3e014c9f593f10a82607439a581f8eb61cc4399854107124fac7484f1389060d3c0da83d7071212dcc0b8dc51d2209447584e8d9e62120c248875b0b6616e47838ee11e26195c7698f0f1d1a387c91786130e6250143994e8d89221d6c2dc85b3111a3a340298e1d102e1b3c9e793f127d6150498087351e1a60761b286c7046d606e019834f03626056b728142afdf3c3cbf5c64f30293cc6beb97ef1e621cf4a0597ea9e633cc4beb57ef8906))))) (q (q (q (ReplayFast.packedGroup 6 0xc940da89710d4638644e741b5836a108403686210c32004c223845d0cfa0f2c7b982432176094486545558c4e188430c84770c5611e409c855514ca1d642ef96c70d1a19f40da80cd0b7e1a8c96385fd13e21ccc53086c914a61cac95645558ebe10843518447098b1e24231439f836a0e7c03d89370c420074009862b098a12ec2c38a53258e27c40bf8737029e1552262d2c700f61314351842108e611e422381db0b4e117429a83530a6d131603d8475003a004ca0381790bfa5dca1cfc06d08ea004c005847911ea01f4bcc81e307a216544b881bd1cf6058c52989f1035a1cac1da90dc80db06d408d847300da0e7c262853b0df624dc1e4812113aa3b5c532898d1b79131603689370242275400984c51176283c1cf8621003a18ac25d858714a6061c96389f10e6e05fc2aac72b22791316310861908ea11cc52a806d126e1554262806d126e188400e80130c560e7c2c38a531176283c96389f102fe1cdcacc48bb80da1ec60fb89368b830f2ca2a455582422752262c06d032a24da234c42112d1072e00e80130716510a036c06d036b189c31086190c5619ec75e406d9b3606d4327806d036e17044ea8ead079a06b43108013048612d47e591dd04a2489a0d6c6210c561cca036cd9b141e0f1408d8ecd00da01ec0dc406d836a366c76681cb0c9e03a42b881851176188423a84690c5611cc0a481ad02c605944f8873714a61cac9258fbb2486012c012806d0f6216545248a37023e14042f687970aaa131442745c19b36046c0da864f141e15c40958a49077a070c23b847308f2170475687590bbe16fc29e85e30df654acae44ed788e611e438b85df0a79170653283250c3218ac23984790e361c1475688950b82173429e8a489d5b3b5c2fe8eac9daf1b4476ac72913e13b3647a8d9b21093a7e3c882009c333a7c70c4ea98e4e4cac6fa4e1994ca1864005862b1c325274a62842313aa1c6c113899b0e0a0f047664e198c42004c31589f10e66090c39483b51c324704b0d822d13753a7e53286210c32004c005862b036e0f441e789d50e3627c412182270e0a38c43998729247209747ec4e31a2ce454c1288f8c9c33299430c862b13aa1c6c38283ab24dd366e0da8d9b11ea1654524812b13aa078c991844712e1366e31586190c42189c75e81b50ae2046c6cd8a49025627541e8961b1376163c03d8e1914a606e472085010e4e0524ae24d9b8b2a06d2294c47708e61aac056935e836b14a432781b50a5225c408d86190c5611cc4e783250256292438d853a939f27541e88d9a836b14a408d81b5149204ac4e74a4f88264c42294c6210c3211d42398a4f0a5238c273dc5fd2ecd38c647a811b0c3218ac239908507a239ec4ea4a4f8236293c7184e7b8256292472ac53b036a1c6a718d085038201ec47a4a4f82361884009800b0c5600647008a4f037a294c0b189f10e6e090c39583b5238207241169035137651ec05849cf92e2273c6cdced5149f01ec0e049cf93aa0f44327452980f629520dac47308f2177c29b41b383661d644f8862108ee18ac23984790bbe14d42c481390a5206d4529873713aa1cac1d58ed6836700740058a49028a10a44e78a49149e06cc0da86210026090c25a8f96949f1d644f886210c3211d4005862b08e600645278a530e6e15d43958f1124ea4c2c2f0876f144a3f4426990470166041452ac67d0979293e23a9772939f11d44e7977313e218843158a530e6e15d439592a4939f27c4310862b035206d42c78a530e6e1cac93891450762055450795b712e1272e38189ca92d30c641e5835c8a3f0c641e58443072d0e7e5248123126d00b6016930b139e0e7c0e186a30b2211cc77781c3003a002c09f8e310a3e25a40f08928939f11cc77781c308f2028c29a8f150a3225a40f38a48873f00b498583f107f2070c1cf89cf036a11842cb864e939f11cc77783f107fe070c23c835d1c6214f41e8851f140a07944b4439f805a4c2c1f8877708e63bbc23c839f1c6214f428f8a4f13971c144e5439f803a002c199c595028900b620083f300ce366c01681430666019c73d84731de211e4719853d14a90cce0338e7b036a3b6c197858f0665050e1b081b506b500b60168513003a002c2398ef10a3e04fc719402d9b36019c1f98401003a002c0168143139604fc1b0402d88e63bc40338e7b0c7611d478183f30802188400e80130c5611e429e89cf06b6161c0168731102e3cfc9e7839f1caa3a6c0bf838709763a7c1258dd8939f0074005813c8667188431587313006273a0a1c0671cf6007400583250666050c7194d9b88e63bc423c80a30a6a3c5c28c8a491b363c5c0518a4908ea11e47548a449ddb11dc23c8f391e7616fa756c72714a53a8e0fe88be9bf33a8c0fe8df89d53159c0b597729d4723d40f388c49ca31c8c50dd2cd264d28569db860293fb1f342d24959878a5212482c9051e9e03c47f5490581ee03b47b248e991d203dc07e902291d33eac07d8f4c91cb03b40788f4c8cb33d8c07b8fe883d74d640f586591b39028e05188df8c42186433e465b8bf21592051c4fb11d2189c30c84f50cb61ab44ac88df13fa286c34c80a31406189c31086c90d764adc7968e5091bf13d40fd88db11be241447284131c9e227c96696d492b328540fd88fc8cb713ec474847708f21d642ed865b142a) (ReplayFast.packedGroup 6 0x24a4492898d8bce57c249ec06d03f224e42e4893d25fe1a6c453883509ee53a4490492f805a01b42f381c3045228942ef930b0bfa1aec0da892f0c064edc43148d38d76218a462c3cb23c1228e22386508e775dcc0da46278c4e458c8b982671f15189e3138fb904ba47e2313d7d304b63eaa239d2a1049609948ef429f91460a7c12d825f048e46ea14fc99b049259f2114c6210c56263470082290e62264a114c98d1c02188431582290e62267a114c98d1c021cdc310862b0e76002c30c8225045200b4036829f08e616540fe88d311de0ed42bc925488e701b423984b7096a59ea239c9a30e6e1884315873b24aa463412491d2853f263470087370c4218ac39d861908e60a7c8e9867d2522094c90e429f87a2002c30c82250c4218ac4c68e010e761cdc23989db2d6e00b40368db9088e06dc82c85a713ea2314212877b0b921a34301886710da4b34443829f0dca189a4facfd92342092c8f549db87a216548c691d313b606c41258fc488e70f44700802d00da188430c847508e615c44d189db0cfa06c425e49db8c3218ac2398e54934715f4522499f879e058c1ce4993888e18840098243079e058c51b498d8452261a405c43f1015261e0168df891bf111c19e48bba6aa15e4aae429fab7e261a114c62100260a7c212949d0486186433e800b044a00b4036807b0b9208a46f885710b1e180c39b8867259a189c3b0932713251d8617d95948c4f56fc4fa429f8c3200b4036862109ee01ec114829f1452267c53493bd0ae2161a14fc229117600b4036829f0c4e1864357800b044a18ac46f8df10ae21654301871910d22634969876105f61ce48b1821713b51d863b089a2845300b403685e70bca08a47008a32931b10844c6814294a700b40368ea3005a07e40364a4983f224948328912927b07e449e4a37ae265272516c69d1c95289601683f307f61d642624a0f898227c621f86c7018254ea016c0a30c1a00b2364c4050d9100b60518609005927ae2219636805b00b4703868d0eb2028c30280cd261500b605186190c56181401685910e3126be35e86bb135d275699695e6805b00b477649cf84ba091c12f8f989397019c15449bba29245641288f849337469c12691f6931f0f3ca3d498d87ea4c8a1bcc37909d5170621085c0923f07e40ff891e92e345ac8ca825322ad25a6a0a972692c7035c7414937a9ae4b9247ac3ef070e0b5a462c9cb1d1122ee4c78a6913461a74516476193961d823dfc8db03ea247a3d8c3010dc11cde39489ea8d93019c15545eb87ba393a2c3c67d1be11556033840507e60aaa19ec1e7067914a62098e4e89a70c64b53447783ce25e219ec1fd11890a7e2e385c5145908a62f385eb12c506d62c08579125d01b603681b5141d06ce3948fd0835b019ca54406d88a2193c0368a65086a06cc0fb92f5126e227c26992cd045101b60d689d503ee24dc14f8435036601b42698a530b9e22b20d9c1ad13aa114403686210c561bec19e8a65085211dc3d884d30e621e4452987770e4e169c88286d10365134e23a85fd02ca599cbd2447788a2193a19ec75f08a2189c30c833d14c22964356878f2cf24ada19ec6fb035a2754239847903ee24dc3818a490bba04e429e41ad835a299438281f7126e11440d68a650baa193c03683bd25ea543445283e30ff21e945278ead067906b60fb893708a21efc706864f081a01b41de81ad0bc617f452987272d72572445888b30fee21143d2839f14920cf437d8595112d0cf61de840d00da0cf412f8750873f173c3849308835b1d64192806d003a002c368930b035a177c52496b7028a1c247569100853f292409c8ed68453563c52941b584520a7c4dd81b5073e18ac30c86210c4e3af4036867d05de19ec865439f8c56186431086271d7a26ec00e8013001604f40d88227048219f41779594870719ec92d42298c56186431086271d7a08a414f89bb036a1b2c17786bd13aa01b400e800b219a47ec09e83ab2f9a27c2114c38314ca1d6414f89bb036a275420b806d0c4e188430c801d001611dc3158479133608a475e82e90d9610fc35e90cd23f63adc8b28145064e177c40585e30b7d0e0e0da89d50baa0a7c4dd9355113e4b3470d429f853e186400581b5044e275420b806d070629942ea8705262a229445487f90f52587c0e7899b012238221c1c9d50782186400582270c4e18843158759084a3af433e867b070651ec8b8821713350e0e33d89d500da007400583cf26a604f44cd90b11c42432c13c8247070642ea14fc619001606d411386270c42004c31589f104861ccc3948ebd0cfa19ec8ee9193048e489a0e5c27305d2391a0dac1b5149201b4310801d0026002c1cf8555126e04fc2bf829f079627c412184d3137608b485c85990c42004c121806d0d46111c2fe81db03963b5486144d3803a004c22284d301ae075c769817e89a71884009824313e2292449b857f00da00744b881790296426c84e90a304a6094485284bb1ed50a7e2aa893707921084036862100260a7c4f88243216a08b49f989ba853f01b470a847321a6385c2108619001618ac18c844312d2519478283592d4e0a7c15085291fe243642698a248aab1084a4e80130c42586c12089bb07a218ac4f8822d0e660ed439491c0873f108447a81f503c624dc4b883d1275506d62aa8ed7073e)) (q (ReplayFast.packedGroup 6 0x3bee811922d012e388277bc6290c361abc316871b01f60c0471090509de70024008801701620082011c2110426108cbd1802308113bc64eb870514cd3bbe4808705119d3bb6355842b2f453b9e2238425263d3b5e12e82471f3d3b5609589149da307e40fb8a0a9d9b3b340cc819f03423dba766cecd1f6a065c7b84ecd833a065486b4ebd9d7a3b340c6819521453b3675e8f71030e3de275ec199033e06447b54ebb841e004400d821302f65a3c0bf4eb7a5864f42757c1f7142d3ab60fb88d69d4f17ec00880172746076c22680e09d4707d40fd891a9d2703a471f81fb12a93a464e28a112e7227e2744c149024d3a0e17e830913391b3650889a905ea03a431486230022005c07086cd13fe0304a0848e583c625d232cc8e50cb139ee107820d22b2469c125807b1f493986314801709f2133272ac009002e02c46dd96da9c8f4434885917e9c7f07940f188d69c6f25ec22689c0875f0ebc1d483a512350ebe48a83af138938864c187051341386e48a8705127538664c181211219385e4ec87091499385638189c89c1b0c3cbad4e098e2e52ba701c72915c537e66fc924f0e7e498a6fcc7410e8e4a526f8d7dd154a2abc34c8ab09baf15f47014dcd85ba03ac16b4dbd85ba5ab45044db9801a000c0594dad888e58da6cdc15507561cac21c92f6988b04e496c4c2d8b9a201a534c44d19b1299622680d703ad298620697c694b30b949e844778ae611da52ac7090a4918ae13c862a94a709e49c1862b85ae4c7431582a8902b17ec40a4a498d8e5522005c5fb19b2002c0ed42a585420a942044a4580f201cc00f4681810600dc00546698e2e5a4a0a3c66926de1a040a34a3d8bf251da51bc15d02ce02aa005c00b25b928ce0058ee69453002c7574173801605ca159c00b056528260058ed0940b002c7534a038016375a075c00b01d527d60059670937f002c9c349af801656d24d1c00b27e9208600593e28e1f002c38741478016051a317c00b0c5d007e005801e804b0094410499b8f1208024c3c5cd2ba925e603385410a8a151c73c98091c6d254671f889e928f1d6c2d985b9111a5f8a494c5b30b725a1cbfa49258eb616ac3ac85b90e361adc326853692431adc1c28536923f247c4908c3b0d32310a490c6a10d36338a48fcce5188a1a74680491380ce244c6da825b1b51244e033825d04ce3982485c66726f523f60f08a8091df161cafb48df80ce097c1298e5891b7019c12f826b1b5123360338e5c917f097c1238e90915b250c171893e912f019c6d68da91b9a372415e86d7051a30d2440c24704ba36b23dfc0671cfe39741258db08f6b1ed436386bb19711ed665486bd1af91cee3ad86630e611cde28385850a691a8e005844904f20c644048f33038e5efcb6c801f2eb25c2230cc6191d2607945dc40ab8016029c055464fa13e3dbc0c38f768c57002c32580ea8b6b002c2da802086ff07041bf81ba8c43374c3da8c048c33079c0ff8bae8b0f079c0fc8b2088f30f34a5a4475881a56e2051c44b02c60f348f0406d85fe5ae2009c7272af1002e051800b03fe01b2005c0130c32002c23a84790b0e39ec50480a300da188431587310f2215e4bb54619801611d423c80130b0e39ec5048a03014601b42b8859508ee28122c3c5870147028c00945878016193a272c0d72cc1028e2cb80a288ef1c9c19ec5ef0a02170c3018867259a212c3be84e50aa108a638185cd1159004e1148013001607ec3df42298026002c46d81f7117d06d606b844d270500b62269506803b285472040198bfa258a009c4fb00da247c005c013005a01b42f4800a80270cf4114802d2cf2507449e80d711be1a8a005c02d00da06d4005847711be1cdc2c396790026006407386bd05de41ba005c1b504520cf4492802d00da5ca4700801d0f12186443386030ae2268c44b876b0202002a30cc1b511be1cdc96688cc836b2494016806d149222dc41f8603005a01b448581b50bfa599c39d4587805a02ec2c388df11021a8a2c3c02d00da079c39b80bb0b0e1864440c925005a01b47698a49116e20fc0da86028c3300b43514587817608a4211949d003a25e435e89512cf2188431587330e5224a200ec229084652743108619003a111c76993c708ba22040d785868e6f00b403696790c4218644df88ef128e26bc0fc8913133619f439b867b255923be016806d03a230b2005c2290c32002ca5282ad07a2089a466ce4113e90cf64c3833d11fa08a4016806d2cf2172449088df1c0224f46dc88ef119a390445b883f144b15e430149f5a0ca28f219ec02d00da0cf449048c5888623124edc3cb2741267e2f48e40867b08a4b3c833d11be24f219ec33d0c42004c12089870e6f1c8c700899f0e6d0cf619e88df845259e431088df088a09e44c78eaa91bf08a431080131d750cf6016806d11be0cf44cdc6210c5638043984993a0ea5dd491b493d888a4d1246fc02d00da237c11496790c4218640059323268a089c33e893d05da0c1c4df493da36645a4126922692734af48f582bd247124be8d982c5246924a691a82bb23cd249601685c900d9243e50a95be8e7711d42b8873a8453243c1148a52924307e4751490f845200b403681f9121e24e4492893d045200b4036890b0b9207e4492892f121e24a4434883309ee248434e94e8925308a4016806d03f2) (q (ReplayFast.packedGroup 6 0x447c116894302962442195c62d016e110c3118733050a0cac39483b523fd0cae05b862d0886188c3998285041e083439483b5057f47041239176850b06cc05b8443130a110c22289a705c60a14221862d0c461ccc107820d228e45a48b58459053e456412a87471f0612ec8af4285888618b43118733088a269c1718447041e004400d820d050a093412482bf2986480491e922907a21c9c0bc89e7095612ec2b542bf8c46186c107820d08b23c0a142c62d0886188c399820f041a46d48d98459053e469c13087471f2612ec8d441b3816e1114221861b0c5a083414282bf0ebe1c6c0d989851386269c171821722cd06ce15f875f050a02dc22284430c52188c30d862d0d961ccc38d86290c361d7c357832b12fe26f434d81b28657083c3948938857f02dc2228443088e0afc49f8949129a250c107820d05c608b410b9146857f0afc05b84430656078c468432b816e0afc195842f0952233c463872907560c3cbb488012ae912a631680b70886188c39982bf065611140088017088e037405e84a905ea0b9c4ce44a98e5241ca195c0b7088a004400b844701ba25fc4d288cb088611144d386230c5a08343998729042e418c07a9168857f17dc14280b7088a110c21782bf12fe26944d38415061e085c1d383370fea4b34a8889a6857f12a405b84450886111c21782bf117e0cac31686230e6618a430d8011002e09b43c3871f2a121b4c07388df13c2279c36380c90e4e425246fc30f2ed226443e58994917f186c31689d9138609b43c3871f2a12271c4e687cb8d8e0324b0242bf857e079c4e842bf8bee02dc221842f057e1f2cab9820d130a085c171916a8f9702dc221842f08b255cc4c283c105c639ea195c9a1269a27da15fc2bf269a0caa254c5f7016e110c21788b10952270c39487850d8e271a254c0b7088613ec2fb81e7132e298c4f6432b932e07b448642bf93da07b448b42bd8d72264c15f82bd20d10b363e5950e850b1bec05b8445088610bc46f826d050a260c4c2897f132e17a4ab942858df6237c13680b7088a110c22383eb050a1dec2ef82cd117d0a1646f862d016e110c31187330d1a1bec13684450886111c1f588bf050a1ddc2ef82cd8bd20b340f38948859b105438489b109522792142c4470886111437d826d117e10bc314862308b2500c2f4828513e6270c4d382e91c821054139832b11610a162f4820d0e5256fc45a87ed050a083c4d289d704e60ba449782cc850b1ca420a83ab2c2647fc1429176917f25b44f689b7117e274246fc0b7088a110c2238e2111be26043468443088e382c71885f72faa544a4c0c62d0886188c3998445088e3bc44e0869b130127064ec897b13ee27042fb84151cbb0c3c4054e318e0a270a705c7051291298e20a84a893033f4438287291385237e4ec897b13ee270445fc4150bee12a61399612816f3b5c05b42918e5227da05bc0b7032f083c10681971d6239741268e7e832f083c10688df117e39ba05bc1970012005c0088211042610942048021016e13dc77941978c3618b40cb8e31095226042108e0b0e36002410680170522386c531869b1de13ae625884b70a75298e53181f503c22404777897a9c1738c477e898108423c3c25481970c3618b40db871b1c16385c258853a9d2f07f41004e0b8c3618b438d8009041a005c148c291020a02c24c0ce310422004410984090042041477944a99dfa0844109898107a21084254840893033bf4718861b041e002410880110c5a084c782840900423bcc38d80ff05ae26047108eb91d2e0aec7054f0f8012006c0d8813c9e0b116c30d820f0c5a083438d8e21247647b412391a29dfb38c425c820f041a0a7a531c1f914c50a4677e8291051e459a77ed011051a409a718c1971dfa38c47824f0da02a3d1c12590069c631084718820f041a3884a61828d1f2209448ab4f0588c63bf610882131dfa1024106820f10313c0e33e829e9dfb116c77bc20d041e0a7c76bc6230c3619f270bce171c2b1c1470a4197819a4c7c0cb8ed708b618a430d820f041a1abc7cd4ed7884238c47108ed705f63bc276bc20f041a530a718c61b0c5a1c6c107820d1c3338c476b91b104963eba35ac0d705ad065e25c8196865b0484b4d4197819a4c7c2108ef7032e116c19686b51dfa268430d820f0012006c316871b0e0a01ec09e8e191e034304867825321e93bf603d8efc9dff452c12991869dfb186c316871b041e002400d820d027a3bf470d8217065e459a77ec2170242083c10690ab2152094c8584971841e08344b846b580f61ad248ac20f041a463c8eb824724411ad6210845b0c52188c30d891503c207e44a489d12a1613e44e389a50da61ad436392b69ddf040c708432d865a231a197d19104a6454a196c8cf0c3618b4106871b042e3bbc8d14197832e233c1e0832c851745cc8fc828b2061065e0cb832d8c52186c107820d0d5e45cc8de824723f1065e107820d053e18a430d862d0d5e5ba403d8009003604f40cb84bb065d065e1068197122a0cb41989198865f0834876832f0342245277dc9bb1f4a092c8d3432fa1b243e419790b29def033498f84210012005c07480b10c3618b438d8ef71dfa3bec07d8ef120a13bf6314861b0d5d3bee30d862d0e36002400b80e901623bea77bc61b0c5a1c6c004801701d202c431486af1dee) (ReplayFast.packedGroup 6 0x24405689f91d221a6444f88a923c646743d482b70572073c1948804889f0d9c50b8a110c52186c34686ad1b7e227c96684f9133e282a00bc2f3089e0d9c00d401186560ad43148623041e004400b80e10da60af2195c1eb117a0ad443e8a110656235a0f8c1f11c7e006c4aa48bd83d622f41b386ca917b10ac3c5489592a24c520f5c4232f461a340f586cb112a36fc44f92cd05da419447042bd857a425c15d91e8912b240417a8a6690fb0bc417988f88df31d64bb244a9841e5a0c49e41b3816e26240d982eb118e25fc05b89890952079449f46cd80361e32365c6290c36084410682a90df25e8a227c1ff14b910b643e8daa86cf188c30d836707ab19f4107897107aa46d4126922887ab091c12f91de873b040c9d1436783d6002415fc4fb0f210a4645f8ed11235080e4dd824704ba3e520f5c6230c36083c10681eb0cfa080c22c829e84071d64011c023016d07ae212846303d6553422186290c461b2c30d820f0c5a0834399867d04061ca48d291ef049a4ad2101c9a70d7a58aa0f5d54d0c52188c3658443137a27cc116820f23d21b1c51c400983d6080c46b800911f20afc21a841103d60a44226844b119623441d88eb725e10afe0f5820311ae10440048ead03fe0a4445e88f12cba554447588d104270ec4b5c420383d60d9c460820303ce23c2101c7871caa113c703868d03d60d9c46084250eb2188c108862d04260afc45e963b11a21ccc3948f3d0812111410188ca857f07ac1b381e11181080e21e88f90bee55820f5c1eb057e4b5407482032ca50cae18482f5135106ce18181b2850b0d4c1ea40b38852396a004c009002e113c0598284857f0afc21641eb86560afc0748759001208440088213073a3a4c22184252c76102403e81ea889f0844106842d050a10ac154439dad06004400b80e90656037c15f8759041e0844109839d00420b6c216844f2eca0a12216c211041a109415480b6873b5a0c008801701d20cac06f820f04220e7417084451d250e761958e931c0e1a3447281e31286257c21f95d886570cac1b3c1c30eb23b9a195c32b0c1a03a475382bf03ea07ecb418a1113fe246c35d81a920aa072487f432b8bb617ec30787872e9207ec36642bf81d2002400b80b101673bb405941f183e22554460820312d907c615f81f303e2235a15fca0b03de23c211ac1af07b105e6b5592e4827b04f44e24143af46521c0cb413d919e006e44a8143057e04f446f861b0012006c316820d027e3be20a5c44b046904f60a582bf112a050c228861b0012006c316871b027a10b41ce92d902f2385c1958e2b1c5a4c7c225887c829722540a1845102960d9c0bc966710f90d9e15f8143084e0d9c46fc4511299052e46f82bf112a050c0a5839d8c36002400d862d0e3604f496c8e170739237e44a84511d5e24ea15fc3a3112a050c228861b0012006c31681f703f621f4b33893b122e22f42ea8431003224444a683d5027e1c6449382bf0e06237c1728a4e912b050c2c685f908a2188c31688952aa2059439985690b521e2c307489583ca050c2c68451052225ec2fc86290c360024316878b12ea542430784f912ca1c64a0986ad12b61a6493d487d83ee0794483439d8656436a15fc213041a5162148c1e503f623020eed68305b1052e2ea84110422084c106842706b60d6437d811b0eca22a43d495370551050e0a1862d0c461cc4107821302960e8c1de839d07323aec1f5844b03ba07944a441dd84260834497414b829607dc49d955103ca25ea0a5c14b03ee0794495955112d5052e21a8411042208340fb87272d72563c44a88b125a636fc97a868d03ca07ec0a58e1b120e22f4962950b121a0b94488414b8df60834aa889651c1604e41e6835e82870f1421a81432b1e279ca8a8a2e828710d40f284110422083445888b925a6204c22b814312f636fc97a868d1c164b1417b893e828722e440988b125a610d40fb841108a2115c0a182910296175c0ee859310f907763948916829707ec473950b08a24bd470a820d042236fc34692c50295050e20884351172204c22b85fb11624b4c0fd81e503ee18b4311873108a218a430d820f042608340ee82bf03b60fac22689831302175c38c86d3132638dc4c889390286385a4c9cdbf0d1a5e8c0a5499194ae38dc51f8a4d0d8e15d494e49818bf6076c1fd8981130b1e2c6fd4983927624446df82e50d1a5e8c48649818bf6070c45892d3003618b428888e71cc216fa15fc62d0c461cc4107820d057e006c008817f11624b4c314861b041a06bc43e85d70bb2239ca8586ad0296040415648e7920254bc473487d8f1621f20eec8b125a607940ee8cd913025e8c3468dbf05d638da4c0ca6908a2052a4a6c78b2a1124ce123825f23b522562e687030aea2252497c35902720d9a46fc1f71219233e0ff89d0917f3b440ff8932915b0c3cac244a9841e084422686b4877717a43c143af84e61af41b7432b86563b54493432b824604844e44285850a3a0c46382ff11f10a1646b81b394220c044c44179875e270c4ee83bb122d052e0a5897f13520bfc4de414b82962624179899c82970b941748a10816f18b405b84430c461ccc14281b3088a111c008801b06560f440bc84a9115a083c1068729117e24440a5910f048e445245fc20f05c608b4486814b222912a6394820f2366)))) (q (q (ReplayFast.packedGroup 6 0x24ae2fc892a92bb083400f848d0a6d255638b931891c73d5445848c388e211bc46148598bee20ba2a8c36f0fc107a627d81e908a2216447185f30aa1240e245966c91bb4cec41e84d490b307ec0f441ef900e26720f4c95d03d236b40f784fb120611ac23784f510b2255446e48c3a0ca17cca9041e983d207bc27d88c292bb07bc27d88d889ab17cc236846f0d7613aa0f7c1e909ea13540f78e070d1a36b44ae89610be62682491c5910c1d07be236846f13f6280450985f30d7607bc27544d588d611b42378923143227ec50084d51425248e238846d08de248c4ca8a2b144e17cc35d84eb0baa536a4cac46b08da11bc4ca8e110176174c04c84d710624dd42f984ec932b11ac236846f12fa25dc26ac5d10d321aec2f984d5209a13aa491c46b08de290450e8955147507a60f4844108de13d427d8a1d144e265446e48fb8d7654ea42cc4fb11f507a60f484fb11c623ec2fb846d08de21622a8c46d08de238c46c88fb0aa25b5242cd2e30aa31aecaa541e98bee11b423789a703d213b40f7c83b0ba625fa0f4c9a710b2154451d81ef03d2248a0f7c5f70bb607bc500963b0f0e26944f1860f135a17e435e96051461269e2fb8859017e02f451d89ad03d2248c4d281ef14012696212963b0f0e09b4222846113c61bec1d196c4934311c423785d3013252fa2abc47108da1cbc2ab499d9162563a4cbc07b0375265635d8ee090b3216427d81e3120521662fb84fb0baa11c423788590f4e26540f188e2932b11b423784eb09da02fc35d88fa92ab1a6471a4553900e25522a8c5710b16165c2a9892d0be211c42368727133a15422a9c58b0b22265c42289950ae217c42a9899da6c222ccadd49959486173c4ca49978b22162c2b8884d132e166c2a985cf1485265e2c8858b132e17d42f88a30932f21342b8847108de154c52194b9132b15c423584710246148a2a9c47108da05342a94955909a25524c9c42127d126464c880c1017a30424c8ccad017e2f324c4cedf1dfd260e10881de807300e400f497f88de11c4403459d8b3a166c4aac7270aa124562ed877a91af00dcba2813e91a3103cbe4485b8b8e54f4adf471b82c659840dc80cf01a60832387c25104ba4552357c5490a8a448a351c03d1c251a061fa93208c5f035c16d462da66e4cea314d123225615148924623820a00ba11cc0ff292d002600482388c370024468442d80121a021eac00914890afe0048a36828f00240a3400b8012002a159c0090d4502ae00480aa852300245194173801205ca112c009056508460048a08841f00244fa420d801226fa0cbc009135d050e004870e80470024317401f8012007a00dc2a50449004657481e5151d002676b81971dee0024011820f07b6083410880111cb610b2008cef70012008c1ed80110c52186c213842900361abc4c48a11142e1a6c0a1420f9dee008c004829080233bdc0118010841b3bdc011800907b1050e107820d122a458c12691ac80133bdc76b8008802f1e9442d4009841e0834004897f2b2a01ec00b4009804600241e689dd0c46083c31687330e52050c15f9227049a46ca15fc143041e091c12f91dc8287083c10680b7a2d2464c12991548013008c004801192fe004417d8a108047188c05b84230286008a004c61b0c5a002438d82bf041e083450b83d312aa386403d88d680470f5422c80228013083c1068ed72b2a01ec00446cd842e37f215fc2bf08a21b341ea42bf8012114415f83d58c46186c1ea49818392406a4bfc2f7002125ee12e8fa292eb09447c849719b46094412e905c92db074c598424f849e096c7c0496b887e4bb24b2c7932461255638289c4802f07ec2288009002d235e71f965311ae255450595511d45257e382923892b71a6c2e392d692a309ccb45494d8a72123a239c4732542455c12c91949293046c29c49438b8e5574aac493f9b8e227c96695cc927754b4add4939910a1b82497c3bd149d24ae28385850ad1249e22686f89237383c01e853a922f2094bd849118bc21dea486c43526760c1497949078e4e563c2bd95288ccb086c51440658cca01949be490180724ffa47cc091020d23c63b589b291d70c7cb1e48e78c4a1ac2472c5cf02561492470c3cf0e69237e003800302fd23460e289af2f7d08e6224827905ae08e43ac842b11a226bc0e2970691a310ac3ac844904f25efc1908a52869310fc1a442a580ce0a92467c5891c1119a62ef8668873f04ac1cf48cb83864bea463c3a92e590ca62d78328821300c408448c18b0a28f245fc44313b51cde2eb87368f2b10a43ca48bd8c7e604a10cc63d043121f6320908e83ab17dc0ea41eb87ee07aa377c0671cb11b4e0338e668d97019c6d446ad80ce39ba162c0671cd50b060338e7883170eac0c54233858a0b02104c20904650df6224837c895310dc740444f8be658721b3c42529b10d2617495f2867f17bca8f429387be0a4a195c067067d0ca62dd86ee8573019c1a442b783fa5dfa0f8c439260907ae2028a0483bb142c29b41b3863e0574822413d88561aacaad401186ce004200bc8d7003607fc4784011802206cc0ee86cb002e12a44de83071195005e09e801683bb083c10883eb0846077400b413dae9207c200bc9a903fe006c4db40118366083c10681eb0656004400b8a1106ce1b2c50b840b084e175409e844f055a) (q (ReplayFast.packedGroup 6 0x21da161c447083e175465b894f0846527422e93231a560e8c67b8729061e4d54161889e933311ac0fe8d528f3b1e7442e479f8f3e21724cac85b191525fe33d83c10ead1b0e3618bc9018230324bec7292ff525de3948d1492df026404b8c5e92cf1a6434d8c5e929f253c49a8ba086431d6c19046ffadaa30320e6c1cd0dfd04760e6811c84130734104479b839a1e6a000c1cd000121760e6885c8c230734308479f839a1e7a3cbc1cd0f2d256e245853a92af02ec0a493a2929f246427a8935170e17442358b9f0d3202646df88a7106a57845c8494b888a108c13c944528f5136634c84d8928b1af434c82f527761b841f083dd25bd24d60fa846a925f12bc29a492d8d3217442f5d5e1106220d496688a70bd64cea361c0bd017e32a232ec6c30efa1974275491991ba246248ecc731c7635ea48cc46b03ea2e72484c5e7172123ce20e895a91db4b4cabf48dd83fa11aa46cc445098922663948be890b31c1449745578632511a2a9d62f047a018c9e344718cf6587c1e0889888d711c42358aef10b22b442068553162e236454a85fb2aa22b8421a83a50e52155c45988b91006204c42f8de90292387455f48d988d60794577485990b21d642358aef08e2154c0f28411152a17ecaa88ae1086a0ec43948b170aae22cc45c8803102623446f48aab157e232c226830d1cf9230e2268a6903b6056c108485988d62bbc2a9847103ca2a54aa88ae10e6a1ca42358aef162e1e2c182923c907702849a5455388d62bbc0fb8a7c88d711c423587871b5a58dc2328a95088611142fb81e115c22afc53e83d12f062b42235cb190baa107c2a9846b15a21084963932307a22b841fa8447152a56b445892d32a5e1d94abb8b0c88d711c498a889f0ffe20ec54a97d92aa20524570843b08d520ee98a889f259a1f3cb7792e515c21ae4221949d079e0fb41f794ef162e02ec97382dd157d154e58c8a7d0aa62aac41d8ad102424c5438288a50ff2587a41dcaab14fa078454a844708e217eca5897d908424b1c22e8ae111be3a3c9cf80b1162e1cd417d87290b3b43440e490288aa729f40f08a95088e108c58b845d0746154c5688121262a543444f83e3259a155e99d8b048aa711c453e81e1152a111c21185fb29625f6422e8b171c22070c9638ae111be1cd4394855304f20ae415484f527fd154e5708abf047a0bbcbdc4471962a154c2388abf162a11142f481f903ce29f454a932315a2105c2ab8aab0b3a2c6442d93150e0a2b8444f88a5293a058c1e792cd0ff20fb41cd8723042e0f04af187808b3b155c5558b0503f229f4212949d162e2b8439496488aaf2c1422281f914fa4c8c56885e904f2263ca3d8ae1074610ec18795bf0e52216c45988b51632200c3d3975306e62c5c57d822b0d7655b405d8ebe88e32c54238855383fe2bba238c4711629149ea98932d2b7d11c62f481f903ce29f454a844726462b4420b8b1708e22aac211949d2f062b82238c6bd04e60ba4405896b061e02ecb308ae0824b049452a446f8226018c0bf446d844253f448d41e98176597a0e6c1cd0b9211c423781ff03fa11b42a988d92cde07a429388b11356112cadf88c313c5154e23684470a4f11b40e681fd0b9211c4237966f0a4e154c458965d2b7e23b44f484e51329154e29381cd08e211bcb3788b12b7e11b40fc89192cce24b2293c1cd0b9215e42a9446d839a07e40ff81e70b9211c42378957121217a4b37882d116222a4adf894f08da25f420f931525ea54c44a586fb12ce1084929446d839a079c0fc890903fe255c238846f2cde22c4adf894f079e10949f98945133e25da0f4c47108de0734b37884d0bd207e40ff891d14ca00642728149140e155c4ef41cd83d20734506846d03ee24d2236c1e9136a07a40e68a0d082210d41e2885912de11b4407845703f60bac17b88f31372266426ac44d14ca035c272827902c25a62236c1e912de07345068185086a11c423792cd105e5724ac785cf0e461ca45288a4713de25fcb91446b8e524cba0e6c1e9039a135449a41cd91ba07a40e68a230ba611ac528883b03c225ba235c1e9039a288c2e9857b0aa507360f48a3508da07345288a5f0e4e15ec99385532a0216720e6c1e9146a23742938a4708d607844b78447003220ec2fe8ed303b652c44dc81cd019e05bc00f86c701561234072903a91bb07a447988dd03ea24d246ec1e909ab13545288e0112de216622088dc89ab07a452f8727146a1354421c83d264d149e0f48527126a048c2e7846b08e22164421857f0a4520ee0f4846d08de3b4c00c80bb146a26e42f986c7107521660f4847108de26da293c5cf0a4e07a4238846f088e110c4b789ef0bee1ca4416943e8a4f07a4293932313a5149e2e781e90e1204ac2938859108625bc4d28e0114a126ee05d84f28a4f11ac238812b0a4d2166235847110b2537a216c4470bfa10b476941df8bfa083c0ef499d84e625aa0f8c1f11006267246ec1e914be237451a49b7905e26d62f98a34885b10b40ed49b18bce4ef24bfc17702d6242241dc97f107613ca4d7cf57135a08940eb49ad81a6033c00f49a9889a08440eb429d81a60a724d0c7271341269e1168376934b11c423785ef105d26861e18752933b22cc6fa455388e211b423785ef0aa526564da88c314612166238846f10b125862ed87870c1d) (ReplayFast.packedGroup 6 0x484567403d855e0ab401e89a2946302f405f8ca6945f022c2664a2b8afa3252514c3230c3e090a513c5a92965288e2be8a92943b15f42c08a7a87430c641d04a19808212f2292c7030a49285e21a8a13887e3eda4c1c44d1305284602094b70a6911e60b5847893eb05a44fa4a0d8b0215f45c74a0b863e1be2504c4cd0c4a187439942118bfa113496d81db02de0842503c57d17e928162e185c51801083e0f3820e93ef1ca4254496f876a5c62107c20f03fa1804bf98dcb153217a44fb8a9b140a09e4a3d961b131e5d4c1d18a89151619ec21d95bf0e520c3c72188b30df61c244018a9306e61624115896f12ce3afa502c1fd041e2a64543899f116a221c35e9631150d2806a1b91fa93ef1804bf98dcb0846527454595bf11624b4ca9789f725ea2a4c1e889ffa6461becab749fb8b8e179c35f86032f964c5a4fcd6d5152127de544885b151527d60af801e93e721ac1e0867b29f527c638489efab7e1ca41d5952a93db10f44f4c0c91491279e4d1840893cb419457545a18b42261a4f1ca0f172927864cf9065172922b61d488ac93bf130456e49dd80c2007a4e9c22d13ad083eb3385fd0386274c226965d25b6076c06c820f03fa18043cc947b084609e40fc8a7314f20f5c15c92c50d1a0aa404880af14ee59a4ae0883093b71ca4a0795be93af1b1cb64906493a707f44e9978f03fe597c05d965d085e599c56c8ab70e5256fc1da822d116622d440187ed2e320f9c16886c715d525ee4bd915693a7599c2fe8e01088e076c0a4842303fa11741d181f914e629bc39495bf045a256a48cc2c312ee1094235878713a6237448c89d7293a34aa4ebcd9118e60c044eb49d9884a52724e9c2c312ee1e1c23589d311ba364449a8b9d131e34ac18389d78cf65b0c6bd49d3858625dc3c3846b03fa364465b89192f9a0bd435e8d2b13a31ca4afc88b3116a200c3f684a8923325dc16187871231239e30b88e693934cfca6e49c78bee5e0a0c4c18921bd270e018981493572e646c28b9c92ef11ac4bb89c6933303c47d64977933211ac4bb81fb1a8a13d46aa95511a1234ec260843b11f627c405d8a69192d25de0fd81f516f51d5e384875688df11bc16b494f8b2a5ac21b1c67b2b025c743a8400186c60002092c57f0249192632486b08d9b1a9c352802285871b34161846b060e3652366c46b05861b344e2490f8e523422366c9770586253c23586cd0846527448789c301f603f44d581e3060e307a4d5c445084651ecb0d8279293a1cd42fd8e112fb2416480980d9034e3d4c11280af0076274429d89ab1fb1270e18389a493834cfc191490f8586243c23549a58e5234b2366c9a508d627042ea86cd12ee09e4161894f08d6554453489c31a12351407d8d3b2a2a22c441992d32bc24c543468f1d19a51b3623586cd0585271e0f181fb17ed25de161846b12ee237417c8c72938b0c1c17c8c7492ef2664161894f08d623741768cb72c3633dc9958423293a34aca8a8d7a921f0bb41838cb8913317a448746cd8d9a325c1848cb88d9b0bc417a8d5485871b34161889918ee253c2358d9512ee55446978d7f0876576434e84f51ad9257e21d955491330b0c4a78899084636544af961b28f6263c4708d2f0e5219ec91389bdae0a521c45786671279257e1618d9508d6253c36688991976257c4bbc1e31841257ebec9551029234bcafc8729045a0ed44add3cb11652266161846b03f6355a366c2c311ba364a161c95b08d60b0c4e481e3176e4cc460646a980ae060a161c95f12b61b344e384450586253c235842304f2586c35480af2d961bc699e8227261d1aa6211947b11c211144c7961b04f24d7415481930d520a94ac3922f0de2271444c495f92b611ac4bb80b50d66257c4e4497792b61b344e384450586253c235842304f2586ca3d898f13a2238444c859312de36e4b4c808327fe0834bd3496f84f2108c9ae82a90c9648bc020853a92cf36e49fc48999356226491c495b858613d4235895b016a1acc4de895f92de259c811495b85861b344e38445129e1ba4aa8842304f2586c4e8895b1a5a33e4394895e92b7253c16186cd138e108c13c961b13a25f64a3d81a7088a17ec82c86e91c2203641129551083e256c4bb49d1a9e65b824bbc9ab0d6e48e44bb867b1cad273636187b520dd22660f18898938f0b0c27a846b139a271c4e449cd8d9a0b0c4a784471c22554437489cd197234b4394962f2f712736161894f2aa2107c3da93bb1a2a4d3c6b049c983c6307a4e3c41f03c62f24a0c8c028d9b11ac0fd86cc938b164c246853a937f0ec497995148d9b253c16186cd08d626fc4e089c38bf61134aa892db03b6342406c82251a8a545445892d325ea4c54a9786fb19a635342c98860937f253c16186cd08d634ec4df89c183c62fda4dfc0990ba217ec226955125b6076c3748d0901b208946a287290be61304a8a88b125a6201c814923d25ea54bc27f80370c16183437d85391a9926f663a8d6b1cc635f24dcc41f0baa1a6477a8e4e936f0ec46f446cd8f1603943da92368587253c235899908a20b0c22288dd1af64c8c67b8705262a227c45288a7259a1fe43f395151a56263c639809707821b324dac137037926ae382870319dd26664cc89a583f611aa48ed0651af50b0e235899911ba32dc0f18c1d0586247243bd2ff285e))) (q (ReplayFast.packedGroup 6 0x386a465c42704f2272c4654e3f88860df43284e3d8e5e5712705ce0b10d92b4634e8ad086f3130435d8379264d38de22382791641269e6f589a69643035cb4e8a64934f50d45e0403d83f205d401e89a700322c8271ad5e522d52c9620e8526964307f453b4871a706065c215933f0c5505d643881f902ea17f401e844d25b602ecb338b21098207f45398b2515012c860fc817516412c9621d88fa964307f453c417590e217f44b1803c82df19b4b46816f02ea10ac99f821e90e35e540f381f910e2083c5358b2101362ccc34e8b2490e307e40f3803d1c6a21c40f381f9166607e40f38b210d3a0284592cb2b15a317a42e286bb2cd220c441992cd10d2221499386030e861b72438c279084a2ccc2f484450b8a2b4430185712e425534a3d85070bbe21c49ae82ab2dbe1dea438c5df0d1a1dac06685390a6a1be4245887095a3219c96695bf164a002405d8ad10d762caa71ac1e703f238d45908b3516661ce445388350d320284b348b2a9c6b00f4300973e9c634dec0834e2b85f6085c8b14e2197761a846134dab8d7636aa70dc44927d1385e0508a849c2b034406a801e9aab0c3419a4ad190ce4dd45688d549c17221c3724dcd8d3a1b926d5c0bb15a136669ba956c970b3cccb06868d0d4e03347428ea1032e03546e64a0dab7e2fba479c6bf05d223ca4d3c1f91b3110de20d80a10d3a28b43f495ea83db10dc705403d941a00f40fc8b4c807b283401e820f03f229dc59d8e3b170500f62f48a0d03da36ac22385fd2962076c769816f017626b40fc89a7084a2e2c2e4899f116a22dc3f6883f12a2180c59d85712e52065caf8803d1709269e0f68dab141a07e45c18b8d20ca22cc40188b12cce2da422385fd03b605249698447262a1ca45ad842108ba0e8c4d34e0b845a5a8a6d5c1f9141a36660f38b28941b28340f68d991b56599c76980bb03f22d245a78e098876551a6d5ca0d164707e40f38b229b3307e45aa47f185d209cc21e84c10d7e1fc2516c5c5107e2034afd4a0d83da38246d581f90bd207b476980bb0b8a276c506820f1b3228b40fe8a80941b17a40f68ed30176111c2fe81db02de52c421289ad172a267c45a88b70fda20fc4a88603167a15c4b948197141a00f6245803c9c13079c0fc8b330d7a267c6eec8b51b7b221cb184dab83f236f476980bb0bd2276c5ca8dab172d36f62f481e716662cd46d5c41f2b5136a63c497289b4707e40fe8a6e94e307f45384d9983fa29b26c2c5e7164d35fe2f48a150ef935f60fe8a9a90bb10fc9a6417782ee2312414c82910b9207e40f885c93f70bbc4fd4d6d819e0a4259fc5810afa2cfa6aac1f916551a2634484cc96335eec083427d8d321a745de421f832e1b3415782ad04fa268c10f80228d131a2420449038bbe240a524c6bb17892406001890093b710fc524464b8876276a26cc5d109b1006e325801a92e325c46cc42fd963203a417e4b0d961a4aa24a8c2e912a1264e22189928473015411c43298b720ca255fc0e9157d0ae6a3d8279088a5efc21182b8867b15cc19e44ad887e12b265cc5551cd932be2268dbc8567109c1594cad817625aa63bc6992edd1416282880688fb11fc23e879e98eb09ec13e84cc8b8717142e18b84848b09cc1224c2b81422a8a5abcb572ad62d5215ec6bf0d3a0af252cc68d0db9284e0188106859b103c52c41ed83fe07b2122c41b061e0b320f6c2452cce284c0f68bf317862fc42f385810b8a2c9e21f86c7142a1e0a509cb7516962ddc4f68b26857b0ba4370424583f217a4509860116ea2d2c5b38b770b8a1b1cadf8899098254ec4f688b50ae25b8c05d8b270f4e141c2fe84eb25b6076424883eb048a1594a1b879116fe0af46fb868d0d3239d45c04b8fadc6180a5c3cb090d7a2aea58ccb1919360c046144b1985ea0b9c62c4b178d7a3522184caf70d422a9a17ec3091c7a0bf461a4181882e0602555c0cd15565efa4f3c43b13cd2c566db928e961b369ca3483870ad52c16132916a95f71aec55d4a19943211ca4f3c43f15690a5e14b89e6848b4de41224aef84d609448ef4ae184d609748ca48db91b636c20c4c1892259295652a856a8937126c33e4ad18bce55b2567c64706c125a621189689203001c514476f84f2108c48046a58ede1a94a7b4abf819a064c555c68d1bb92a563848c1a85730ae41544a878d762d3a53ec63f2651126e24d86630ad5299e2d485a70acd297e2238e012cce29761eb845c94af185c9a14a558a1a1cca529c66f28a523ae13d808e807b177c283966d0a6a04343b5803c82e305c44754921924214e2521c56b0a1a2282480d35d12020aaa4c4c98922be46a4126921483bf02f45214015802a001cbaf81de94a35c0c1574873a3ea485412b91a88ad3102443982970ad1293e8da9229049a45aa526c1c10a6612f201ac0352f6d291e13c84232b124d72522c613230916ee2dd8872948702fc6574a41a9ea0ab246dc8db1b89270690f8fc704a2475244ec4450846507475f89c1267e4cf444e88209383111413c9699283a003c4e04a3f855e192c15448738b725d542044769abfa1da23d5c7ab10e528f621f8bc2919f177c4674a39947a28e45f94a3d817e03045e14a3b82725aca276c5e7098213b251cc0bd1925249e13c8926946f122c25e4a35841a14e2519c1bf185606f2373c6e714f6) (q (ReplayFast.packedGroup 6 0x599c6984b4590221d645ab859f168a0e8c0f28edd07720acc5ee4b458b3e10440f28b4496af0f143c88305102210ac21a81e516ae10444868457101e4b3468f95f919552e4635e89d0936f4b0c4db4b57860a2d5c36896670b4e4dbc34695db195635ec208895896af10445a24811902231e45ab82f7081e0f14b5c81e51b223a646114b57902231e417b8b56971b0e8c1d683b91a6233f4225855696af31e465e8273081e20ec4f14811902207942088b56971735ec68f872f2b912d5e1e28305086a115c40792cd168a3a6427297412ac657225a2c305086a2d1422b48d18ed63b12408c1e511a20c143c88b57078a20425abc6d12cc2178c05d80e516ae5ccc91b4b838176551a5b9c0e5166920ee21a883b1a620ec4a144b69901e4b348328d8090771b44b308d810bc602ecb2c4811882210d4438880f259a5b54655881126ce203c96684350d7a1dfc8cd869d10752346208843517962ee417986bd0d3a0284af587e126ce4b3440888850efe5e344684b57886a0bcc35e896b2a9209cc6344b45901e2cee96696d5181d2cd635e82f3246d29de16587eb110658c2537c4172e2d1f1e20b87a10e121f1a535c7a12b220e7a4fbd6632751278e0f28c2291db01bc00f487191a2115c1798c328fd310349b383e9064e5b4a2d1c3b11919167e532844d01ae056c0b08870859f10ac16744d9902612561de88d0825f04bc09a801e854b1624a3b41138142315a073c11313ee25b424a8e110176039cb3382a5171629dc5b4843b170629bc5c6841f0b3e113c59d868d0ede2d3417a89d2854b039c24a8a6f2cce384405d85a30fd20a9426c8b71172a2d14a8a876f11da22c226cc6991b7e02644dc889f114e13645b542a5854a278a3f4ce110176599c5cb8ba71c122dca2d1ca8114f229cc5418699083e1fa2152c2a516ae2d2404c889f114e136621d8729259a20d43c085a309b1125624a8b9101ce29bc59a86990ba229ac0f189b9165529ae5358a79083e37925d0c3ab2b192e260a48a1b8bde1c9caef93632a611e7e26086c71711039e07382c30f3e2e2c53b8b8d083e078c59484470bf63844bec94b1017617bc3938b830d76167c99392c9167622c4346842325a61dbca0b93151d2a019c5ad80891cb63a3a3cfc0e70f3e2a045d385d11722107c04c8e11168a2e545078b550ede1a34a7f87668f3f039c3cf86990586286cab588a7110e560250dc7272ad6227c50d8a788f3f0b0c2f78b351c2202ec5d08b970f3e20f6993883d2ad9379635d893692771c1420c893a966b2a0c0f18b3493d71af414c40e79b5a039c24aca7703c62ca2073cdad17221e1c073957d01ca27ac24a4b91a83e2a02073c26d1c0e191c6d68787084a232435886250e6254740734b898b961c9ca914a6f8bf2162c4b044958e6a2a1c95f872714dd039e0728495173e2ccc6f28b9516aa1c9c36380c920a64254bdd808301cd125654392bf0e4e39f473d8b2f092a2e42292c5010a492d9e4ea958e959f0bdc53ac3c508ad29be3948b6c93fb5284af349f782262e244fb8b7513fa2e2c208950b169a2e0cb6a88b910260f146f449f7822627dc4b68a7516fe2e245bb8a0f0d7617cc5a58a6901765524ab6843b0f4e2d9c45a966710c625da4fbc11312da2b3c5c48e7f13ee113453749f7886a39b435d89f69cff2e2417984330d7a0f84736844b14e6283c5b54e6d99b202ecaa489f692af1cd491a43e1876257e445c8813116a1fb445988030e5237a41f083df2d16255c1ba4e63908a0e7a6aac5ed2c9d2e2627d8e64968b2a045a28e6317292b3e0fd8a8093fb07ec53b49f783f629e20f7c5cb03dd25b627d8112901b1af4260880c928b0a643c247f1aa1e14044fe47e98876113a089c11309f913be1839340854b174434c894501da554a089c1130136108c5d18b890fd2111413c947b0746174c5c984c109de2e9434c841f2ad6033445288a70ff220d4af0809103924d7415c82a916c608546aa82a489df51ec1d18ba30be61aec3f888b3116a200c3d384ef01763afc004822b16de38dc394896d06ed2036064953a8fd32e8c5a98b930be610fc35f8ddd0f050f9639483ab1cde0c3caaf4299916a1fb4459880313ed026e5d18b8916861a743f48a7f01360c045c986bb2bb21b841f283dd05311fa63f48ba317122d0c34e85d301422e4caf08831259a1fc635d92e310c62cc400c8b9c8fd32d0c5d18b5317121a742e9841b014257ac3f4880d159d12562fa87f0822739b473f8e8104f22df45d18b89111e070c22680d714ca0b5c5c98063086a4cec45892d3092a21c408986f89d032df45d18b5305e61e4472f4e7f96fa2e8c5c48b430d3a0bfcaed8b9285a30f9c1684e7d8e4e2d0273dc72716a12e863938ba09cf3175c29c41ef8a0207ba73ad73d101d39be20b961282b311bc37c400180020562736ce9f14fd39ae2b3856b0a1a2284b404e6788561decb6396e09cc3566cb704a0b84f211245054e5f81ca1af491b4a6f969607ec5374acfabc22e4a543c6bd150d12a617784a8948329041fe8ace9acf19e424c49e393c62d523cfcd67174d12565d18ba50a522df2249c493092a1e7a72cc6bb1c7b1c9c6bf414f9bd6053c71e4c4995b6025c6244e5584fe007a17ec2fd1cbd0b3e15582cf0ef505360a7814d151531c66388d8e9c371c24b2849cb84fe) (ReplayFast.packedGroup 6 0x9be2fb961282f3044c1f3809b084a1d6417d85a30d3a0a5433d826f017605e435d81e1181d05e60bc86df181e220c2f98d98852b07845ee426f819a38fc13882fb27e60e8c20a82170aa21ae416d829504561f943ef826e8b4707846024551819a38fc138855087cf026c1f385a3188230cc634843f0be61eb4bc18c4e8b470f9c04d85a302260f9c223842514b9168eb3385a3195632dc33d82fb22f1168eba0843f1c8222c49b3883b0d2235a215ed5272bc1051e0a395f9116222d442e888719c20af467441479996345c68f841501421a740a343e787ce2ee45ee8bcb180a105417482730d3a1af410b8551852a4d9c49c43e783c2026a193d367110a1b7a0c5c18b0f01044e089818509ee0f9a142c44102aa1cbca07977a822701b45be87eb0226342c21d85a319aa0a144b1801914ca178c6a981491a8e1cbc35d878511664d8498396191a9d0a1603685a319aa10a40898d0b0876315c64c82e904e61af46a380e50aa2106c69e83270bc21f841d7868d2bd6072477587910eee49b414290fe8aa3315c20d86bd04e60ba42a8883a8b4701b40898d0b0fd62df41d4830f0b4601b40898d0b18ae326442e88b12dd5051e2f987e2822701b43f58b7d2cce354c6a386bb022610a449889630b4e1e4435887270af621940a3944e9263044c3f5806d1a8e1aecb3380e50d61044e036811309ee34f2089cc5719aa10546a38b7d0d3a130408981210ba6540a41dc41b2c591fae03697f116f91fa617d8b448f5b599c3488c728dc308b465546b19aa62df43c8857b10ca166494f46978be639ba348c3c90d0b19ec48345a38032351c6a986bb2e99155e2bd8870892b47dca73915889270f0c66544538d7a5cca172c3df0f590a4e2bd89aa80db01b463c840f05ca0a4c69881e5184600646c882f704250a4e03682e508a61394149445380da278a193c5f30d8e4b343f5967510090b960368c79197a09cc172840f03ca308c41d829383ee2e8a036c41100da0c9c2498c4f0526114c226965d18e60c141094493864e01b414984e508a50a4e0368292864f01b42088c3308660c9c6278c69136e4cea193c06d18660b942198411052631a499d88b91026573c1d1832708a707dc5a14327889659840b1965d017631cc4eb822b2a322984620429388a21862062c7172d4101b60fb82ff082201b4149801912c6178c0628435064e22e44098a74875f10a4b0b4327adaa2e2a188ce052c02138a062ca650292258c2f1801901ae11442089661173a2e4c21a933b116622e49b0881308ae0c4406b96610d0901b60368411064e0ebc2d184290d7a0314441845107ce178417f879126de1a3437043af88a25b9a193c2ff2b9e203c9668965018b4b3417f83af2daa347a036c411018a0a4c225806d06270f342ab406d8da2178cb3080bb2cce01b422983270626390465b4327916a22e43f68813092a25446414313877a1ac2036c2ff2b9e203c3f5806d12a232da149c1e508222cec4078435159d031622883e70bc20bfc208888f16a6112c14e9667086609ccba086bd01ca2e4c5ce880b1c8225ac18688b1116622d445c80bb018a4d843f6881325b6075c16484570b6205240b6822b074602ac1cc849f05260c463c888652c962e6a149d36712620bfc5b1831306220a4c3f48327013a1a34348869709c6124c702918290930e7c4248a6e8d634c4c6414685877a2d8a323c6470d0a1ac24b2d6d519550b9617982e518f1240eb4293b92d75238e03d8f2e859f1fdc1f48271059d21c6393952b286915660dc85590381204600f820d120517468328d1e89bf112ca2343e781ce0f9c6b78d3d0466137c60285d109aa3294179878f1cbd174669e8d6f18c21acc75982ff12c908ce1f38d3d1ade039c2e88c050466135465284111022345c6b189b72da9204626a8ca50d7a0bcc219842b0eb21b4430885e304e2390472d88b919c2204c23a42339ade318420782ff04663a642728d690426345a119c43518c20bfc2078ca504e61af43088d1706de203c4388d632daa17cc45a896b0fda08cc16446118da259842f18cac8ba30f9c26fc1d10c41073608e8611039a0c4c19b43e781ce0f9c26f8d591ab6107c727889f259a17445fc965b2b52326474c84e51aa637ac68545d187ce137c6ad8d59083e1a642e89569126d137e1f3878f01ce079426f88111b2e308c2e88e9909ca13546c88d311d66238c6f548119022135461285d118ee2cec44f48118d663acc40885d118ee227c96696d524620bfc634481198f60bfcaed8d8289bf07941f380e709be365c6118cbd08260bac5c68b568b3f115493644df87ce1e3c2cf85d10d3231dc44f92cd2daa32ac1798b3509be48c22cfcb73197d0f9e07383e710222e9c2cf8bf90bee110413c842b1ab21e4433d8de51a161ca41da8df51c8622cc37d87a50eee1dd43aa85df0d4e353caf4851924f2512c93e4de5801202ecaa38d46974f3264b2d8d5912bf0bbc35e867b266e3902408cd5918ae1a7417d8811174e2fe4272965b1a8e342c35d895e974f356462b82fb0d3a19ecab481789023315c6ac8c990d7a20425a2c21722c920466ac82fb0f225894a11923687cf039c5a28811078a0f9a408c811168a167c4f143e7882232f40f283e718452da628095212ef52d5e5b493d087cf0bac41d93d112b20f9c4078d912e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c21d84530e521dfc45887c50bee19ec1da8e430df61dec2ef82a719061e8465942a78bee10ecbc182a6901b345c5f58c8d1a3e110440642a799c22034674415780b610aca4e868d054e03340ab81011139055e05480a50fc638041129741278e03fcb1781571003380439a956301ca114c442870f1fad1f8e3cd87b917d61f5e6078bdd179617ccbc147b988a64b9433d93348efb018c0df468babf20bbc4f542058bbe399a065c05b085608cc4b6949d2f7e1a2c02d842b046625b4a4e845101d21df4a5282af074609c43f181d11c025d0410287d70f72032c3f5cd311cde33f23f1c05b085608cc4b6949d0fd6308c69887e319f91fae3718bcb191a320c3f1c5f71cdd1b8e22986e28f37308c65e8d31138e33f23bec05b085608cc4b6949d08a203a43cd81d12caa38043289741074608143eb87b90196055e65e8d312f0633f2065ce012e821cd4ab181d101ca03a422988850efa414c45a87a705de114cba08ca5195632346418cb7012a55b4187812702ae032a3cdc79b1846360465e89ed1add1e6e229805b085652743cd8ca5179632ac6468c830bee1104aa48e6f017609c4b8081068f37114c02d842b293a1b8e37184530e2b377497346e397d657e4358c2ef053108ce02d97c504651a2e13c8445148e1be4003890106464cfc49e44c7acbe52b44d643df898e1e6a1d9d3f703710e0e1c787352ac644aa18fc6871041073697481ec828f0c7c0989596822746d4b1f923c816f07945ee406d882a39d4166405b80da016c6ac80b7028e0f44b0d8cbd022634c41da8729039a308c7008d8101ca1cd4b2041cd80b6044c698806d1ab202dc0a387292c3632f463c82e3087e17dc0e686e30f0907366988cbd0dc60a620a3c0b700b631e40368d591746044c69883b308761ca40a38cbd088a07846118b2112c6006453282710bc636440a48781024e15ec48388b111660f7c0a79367100614041bb8d8b04a6093440d96c6828f0b8c698843b0e5236042f986c71289044e036805b1ab24b1c05bc05b19fa31e40368d59016e5de41e081471a620c3c0898cbd039a308c7008a651d1236420e6c30f08761ca41e0841514b617dc6fa9613116222cc13b82750fee200c19b833506ea0dcc383804f02db08c40e64113861e1ca4089896e828f016c0368d5913b202de02d8c7919fa01b46ac842517460f0c05b8d3107ae1ca418793f3197a5c64089c85d100102de02d977900da3564212811327e6051c611966701ae29946c88327070e0e2c3f28727016d051e02d81e11745044e02d977918f232f417182731b0203942f986c712d6459405d83268137231c6c8801903e2308a02dc7590226109404d81472c3611149f9949d074605b46208c4f0cf60c3c394843b070631a42f988751c8622c445986fb0e121fdc40187a518de0dd41b987550bbe052412882470ae21dec532805b082e39bc5dc833504e25e0408d840918e65d5429c43838136044c212816d0cf6527462796c318d105b617d8113028e109404d949d2c3605b435d8ce91a3e085c39483830d16539ca1691688d1733a433d82fb26a64884a7e869d1222358a1c1c21705f658049a9868b22d105b617d8113028e109404d949d2c3605b41c194e7291201ec3f4916524563eb434e824b19c246bcbe08910870719ec17d9223267a4cfc11188a126a6489c3948cca82db19ec17d868d02da1b7c6658ce92a9e220a193c7212572041a0b6d6010fd222bc9a941478136044c212814707a2531422e83f50d6205b464696970cf60ed439491f723fe5e7ca25416d8226026c0a383d1298a0ba435e842508ca11741fa88d10cf605b4488871501ca47ec91194bb00f646bc12a8fac82db19ec1c187e3064e20ea0a3c09b022605b41e786b10226026c0b683cf074610940a38c83191a105410b96970cf61ca44428bcb0fd6116471a48859c02039422989568fd7323439487eb1905051e089809b02da0f3c17481471722332a0a3c113013605b41e7842501ca114c3f494fd2c0224440a3416d8136044c212949d02da1ac661982ef110905b63588c8302da085cb4b88be8d630ba435e88e70d6124c633d83c10929239e1e08217117f19ec24a488598662e4462747eb861e17dc7218df52f02584c37d8709116232dc1388cb30fee16ec2c485df12920cd23f0c07b0b2a07020b6cc830756323204dc113084a05b43f0809b27e6006453292c707461cd43f295630cf6489c17d8b43189e31cc21d89068fcb5224a1d862e813713dc04d845301ca5a5c3f28c2f0fc648aa3f2d69726ad1f8e1c1869d186627446274383994a274468b409b822605b421283cb0eae13dc22980e50706026a3f0c16d02264b1c27b88ef0136168c3b0869d0cf60bec39487e1185e50b47e847e1a442489c46488e70e651f7e3b08b9105791eb650091fe8ec307845f5438387920e0a3abc3cb06325e7c33e94bb0cc622fa0b6c4f702d91ac64e88cca89270ea4249469784e61a5a1f3c29516c50af60f08bca82db044c1f3816d084a4fcc1d1809b0cf60af400c8c7318d215ec3938551aa524c9a15ec16d11dd05e62bf875682db044c1f3842527e60f5c1f3817912c6169c53280d70386044c21293f30eb20a7471f816d070e57bc13f801f0c5e4cf49e980770ec105e604d81790b461a740f08c0f17d621d42e980a10579) (ReplayFast.packedGroup 6 0x22dc41f82e3007a180ca468b992d8e1a3425642e3888e419445b883f0d8e179c30080ff0c060f9c5cc8b3f1da609cc1718cac87cf15c438b96c707ce218434689ad1da65b5c725948c81ff4c6435580ff25310d2614c832b03fe0d222e8c54309d50d260fc83491702107c2f38b7f09ee56a45ba45a38bce180a1a4c44708421804262429983fe0d240fc8b77085218045ca80e50d7a267c45a82ef0cf6221c14c86df16d61a34b3387572d8e1664a4c928c869307fc0fc8b770c022e5c3c48b952e520d2459e432b8b46179c2e485d10656179c2e481fd20ca22dc41f86032902031450e432b8bce172419585d1807a07f483288b7107e5204301432b8bce17240fe9065116222dc969883f03f22a0c20f87650df654bc53d832b0c05168e0fe81f914f115be2bc8e3c8aa330fc61d85790e4e15362e28d7e83db07b466244c78176276a249c5e90d7a1a74aaa443d8b0215e45a843e7a8fe04cc08a889a87b715e444c431388960c4a1ecc72713490e862f289088707131c09a84c702ca01d40dd43418af225da195d6a129010c863978deb2a023782109c2eb04250b7e38e803714250af63599162852b175420a80a1052a579c44f88a9100a1ea4aff42bb8e0a1d4c448889310964b4cb5742a3887a562a150c5dd12b90a6e15f814701550a5635080a10536579a149c98121890a46390831084f75564385812b05bd08f60ae972a8347001c0018182831314cc0dd40cb81960624131824923ad06268c78257229d032e92c9173049a46f204dcbb9042e2f7203bc07700e2007a02dc4f700b610ac3ac809b0346070c0658279005a035c22689271d4218ac16b8f330152065c33680630d9a260c73085a72f5d032e0d181c30136032c02d842b0312111c22e80e5258e0e8c14a9731047a154c13d87172d8e0cac1b083fd06360aa40548669135a1cd4394854d246a479c15d909484f7154cb9880e5057a061485f819503323e748e7859900ee35b4769423d80b610ac0c481a3088e11741d1809b258e032c0e1875906820d3c13d823d2d8e04cc09d82a3135a0a440838db3278d08f6b9880e5030a5b3c11e82a1057a454412f825d23b23e7401884bb239e0a4414942bdae620a54370843b0be61e0c45987a5045a32f4659867b0e5215fc3aa42a1ae6203948d782950dc208b49a78cbc852b323469886e30ba1062604d879110ca032c0c2960f03460a841ec8295057a0e0c8e185fd26f258fc11e8e8700c615bc0018fbd2f560622150c09b0f2221940d180cb0542599c0c2960f0b320a4c190925702460d4c879432183ee353a150c1a30f22016c04d95b30632070c215844b1eb21d6472d827b03e2032c0c2960f0eea1ddc15085a90b4e48041b08321070e0e246d393ef224248f4909856f246e114c2a78d908643112c52794c3289600c41904383830a1cd439485990526495215ec2bd045a0a52190c17307410af60fb8c98852b07dc68541a38136016c215875903460a5413c96bd088a2e1214ac29501960af40f08c22857b0af417787de852b026c96381a2843f1d64004880901aa186a0f8c1f1060a0bac65e41f199320bbc6ac41a39bce032a04dc05b0346026c0b7c279038600b406b892714ca4cfc00494a68137032c0c283e7043e05bc0d1805b0196124c3b085a3061e10ec394809b03e2303c99d9547116602ec401959f1d7d087e065818507ce032c02d816f0346111413c800901aa186c37c830d0856282c0cb82a9042a0c8410f823b127a1ae498e868d0786105c09081e1066a308c3fd867b1c45068e0d1816f01960e0c6708c83199633f421f87290d7a57e41db88b310060a540728ce92a8e02ec769873519ee48d415d92648707068c02d816f019610ac249838314be124c15e843f0242105c3b085a303c20c3cb9e85d318461f0c3fa95f9039e5bdc19a4383819606140d1816f07ae228c0be83828527061414941a382de110c02d80cb08560f6cb33845d0746153421f81a319fa1a1467b454d996e32f465587270af619ec2a841a38196016c0b783db2cce10ac221845d07460484ba0829d01ca10fc3cd8d6f1b2236042e98727286a15ec3cf890709821b1c45888b3116a21c46c588070f821e9c37d85df0ef61a9c3dc826b034605242a689bb03ad1ee68669235245e51048b2824d235d1e6eba0895e8dc722d444386bd2c610f6e06582bd03c2308c35e8c0f1bba41920b7c3db0dc6032c0c28cd500b609e43cd8d0b111e231c01680d7089a354c0b782d68f37016c06581850012035c447471598ea16fa1edc0cb030a4bac3c886e31ab2326435e80e507b649b2371c1f7019512a6280884f2d0908ce0df83530375032e27b80ca81ff0d4432840cb80b608cc215896d293a032cb94957d08c611941fb83d12ea21f8a065c05b085608cc4b6949d0196586c1e8932307ea0fdc21784471bde039425492c5298e03fc371872908a61dfc45987a50e520ed433d81572aca49043aa8519196512a634684a90dc7308c6c08cbd13d235ba254c6e30f722f2a07fc0ff1a61055e45a87ed1166200c25440ff97d6323435e87148197016c215823312da527406580a902ae03fc13c84450556089c153c613267a3aaa07fc15700b602a405280910856527415396551c020894ba093c703b603fcb1785a70ef65b84a5b827110021faa153c79b101a)) (q (ReplayFast.packedGroup 6 0x79c1e883252c3605d407f875f084218040ab85410f12538c393873517da0ed4938415783ce03fc0ab83252c3605d42f283830e725c4444f4157864a586c0ba85e5070610843008bbb0ebe1e24a718e410d7a1c9c0ab8bac909707f4542480ba7e605da07fd67f01fd1dde394833c8ab307f43938899067a2b7207fc1e707a203fc192961b02ea15642a085712c2a01ec3ed41cd8c021e2461394e30d7a07345f74559a98a079c2ac889917d91566192961b070621ec0ba40ff90fe079c6be81e70f3603fc2ac857911ba233c1b6455986da1e54450436d83fa2a4a07fc1e70f3617a43ac83250afa03fc46e961b07064b1c174827303fa2a2c4f3841b0e4e1e0435e880b116622d49b087ed06da577a07fc1e7064a150407f88a107a21084425877702d61564a5a48a18cf607f454587292b7e0ed4a94487facfe21fc0f38325177a2ed446785e917762edcb0d8579003a0e0a43fd67f10fd22160fe8ab090ff144c0f383250dd6586c1c18175177621ee35e8e3c90e34ef46e9486d93aa544a1d9c4290eb20f343bb83b290c319ec5cf484f8d3a382c301484b87a2108418c877727ed1fee04c809717611ece41287fb04851dde18c95d3025e071c4e542dd94ca05840ad84e501ae113403a82dc8c8f299406b844d020e0b743f281eb0f650ebe2148791075e191c3bb483b86a2246a410c57d1a71206e04c8c488dbf00f42bc86de901b2cb42b98b2e814f09fc06884cb014e023a400c82526f61fee338856a8fd7111432847e3a72a51723efc44d2d3a075a3ebc7d715c23f323ebd229160a3eca3e0d54115de5df4914446f8d76350a16ece552d3101f614082dc80b3016403e41eba8ce07ac16d43fd87fa11ba335ca550acd07ae16b933f267a19ac0f547b984f2109c43d47a38ae21e8c0fe8a1c8f47141c9c046e382ea1b8c21e472582aa5e6a2c0d58f116e20fc2f285790b92180a2a8cc190e722ed2256c1e70dbd05d607f85d1087a05dc0f38c1f02ea300c2e286df07a24c8c1fa85e9133e22c445b92d3107e55ac3018c211bde58520bacc1f11ba07e459783d102ea02b4a52868d0bd212b20bacbb70aa217240ba85e90039154661088f3181905d6b0a85810e2e39cc59740ff8ba210f40bb80ff03ce1c94267855102e91c96267817507a21084467845d085e17a438e83bb116a22dc443883f2be258c460c40ff83ce174421e817701fe1c9427b83d10c02301c4cf88b7107e588c2f488cf140a5bf430141cd887e07341dd479f8f461ce2392c20f0e4a233c2e481fd1522288c6c2479b83fa2a62392cd7d03fa2a1454c88f31521161e03a88ec81ff174421e81772e1a03fc3ba81f90c022cac35f878901ca0bbc91b40ff807a18043ba87250b0e04f41fb80fe8eeb07e45994725887e17a4174899f116e20fc0fc8b2b1bee57c434696c716591c7636386bd18211bf609c858920d91bde06480bd16151bae2be8bb48dbf07e459746b180ea007a2e8c43d02ee07fc2e881e717f517462e881e717ed17462e886b103ce5e543008bfd140e107c51d862117e60bbca0d46b183ce2ff44fd8bf28ba35e5446785d103ce281a2e8c1e70bd21742308c6fd0a061c9418b86ea8ba317245f986bf0c0636f4436454d83f22dea21ec38302ee079c5df4383870605dc21e854d03ce0f44210949d17824c8c1fa841f0a4e56fc5e388b102724b4cae5835c8aa31804ab3443d870605dc2a681e7087a1544a628bc08aa3172444c43b3863205ac1d9454d82ee079c0ff8bc2887b2f3c2bc857d1792233c5e3438382ee2c8a0f6ca39156d05de0ff81ed02ee10f41c18c8503fe07b40bb843d070631f47008c810e4e15e463f86bb0b9235fa263ca151bd50e0eb3f8382898b226443f8d7e87070c4c64385c907060f6c64b43838b1e0e0a21ec1ed03fe05dc21e81fd156510f6b3f84c682ef07b40ff85d10c2205dc01e81f916aa2d345438e7b087a15320bbc5510842111c30084c5088e180407f81f916aa2d3c59b82fb0cf64ce4b6187231cf605dc5a4461183f22d1a2e8c1ed1b4515460fc8b4a898f07f455b42998c3e5bc20f6c4c70dee380414c85d103da108ca4e85510d8e41946ee86de8aa333ac66386bd0d62267a0f6ce010e3a1b1c36f855120ca22d43f686c7087e09cc1f382e90c2207b236fc5e919f21b7c67147619886338caf38d008e3b10fc6758c3d07ce336a37bc2990bd2174401e81f916b62d845ae86df8b8a1c72263c29903fe1bdc26385d189ee1b7a263cccf0bd233442e284c7098241943638cd3116222d4b378b270f4e1742263d65f098e334238ec579164d1bde14c81ff03f22d6236fc1fd0dbe0a640ff8ac91c0211ac371c5e50b9215e450a943486471bdc19146e18132025c61d46df8532124e0fc8a7085c70ed4ad14113845a044a14cc1ff05320b8cb3f86010f220c4c07284930e6a1a9e31592bf0cd31b1c58b44938626124a315c727121d186e2e483da89270e0c2b885c90bd22c9c44c8d0486db0db416443e785d2124a171c29903fe59fc2e481fd15e6267c45b883f05c6083c1f3897685c72bcc4cf88b125a610fc30082fd1546124c39c8ae915ea0b8c2f083ae87cf15e41a4c5e90c050cae1db95bc85c71a3417e843f15e637dc5754299865617240ff829906920b8c83288b7107e179c300879110ca2e3a171c5e720ca) (q (ReplayFast.packedGroup 6 0x298c64b431186ca29940a482a119f606bc66940d3acbe034c067820d062112360a482a0862305942c4899685430eac187864a835f29940ad816105ba10949f981af0c8d0a6e34e95e0852317743689661053a058c2d880cf0536051c148801f041a01d4bae42258e6a1e4435341a98af21212055c5dd12c6299416e80a7054216c40b0815b044a06a4055848d0622010a263c1ff192d0a864b18a65014e16bc0b0815b054113165858ac513b62c02261cb870d8e1aec56143af964e312a19ec3c12ac9091619e83af048a21fc0fe81ff15da17a457c85c91622148c427433d848a07f41d785c9098e130c00d84c513b20cf2262c3af0b92091426384c30989131e26181ff03fa006c5518ac915d217a4190c67f2a1d09161d785c9003609140ff8321069a38046b28c6d098e15c42ac8cb1087e0f9c6c345599c0233bc16e8a6501ae13940a4815b1a4a041c18794cb03820e8c32544c79c0235d42f48b270c0632c443384e5259a361c43a8d24869b34e46a6965f1d3202ec64a89db1a850c8612283af0b920c842bc834d098e319465384371af1131e2f28b270c06219c43492cd26ea0de465a434d8bca1394301886710d24b349ba8deb1a360de469443218af2357c2f28321164e3282190c5e509ca131c6894245875e17240ff82450bd20c841a6857d0ab115ceaa7889e8ab338042ac85730c0621a43e2950f18ce2c9c618457399462c9c6b0434d9c02006c0bb84e5199215f444c43218bd20c842b9834c8ab30b7406b81070122180c9b487a0864314042b985e9003605dc53284e50292180c43483212cde331c2608cc4848b15642f486fd003619242a682450e011536b309667017634ec64b89db1a89091600d86490d2e09146298c550a9a30a2122ca172a1e1f0c96683bb0e1a34141228c928e1b1b1c51546979a6e340c628869719211c062f486030e1a21a4648870118511bf600d86491d3234ec62a8d450142543c26087c30f921f14417883510d24f0428a86028c9305dc74c8cd28ab3192400d85590ae6179437e870d8c062c9c4348d3718a61c063e2950e8dfb324461487f11925192600d85590bca299427281490642340c68287f1188d15660bb84e519a21ddc661454d83d2276a1d7c5c903fe07f427b83af09862bb4291ce010af211aa261c1ff03fa006c2b9846b2cce380474c8ad915462b2455b885d1162279219ece0108d6140422384c3079e058ca4e83ed07361c8c291812b130e0cf45854523867a2b32261c501098604ac4c38b0b0eee2b9a261cac70eee2b321d7c1ff03fa13dc1d78aed162238042358e591605121635d8d7e875f133c27b83af003607f40ff854d03fa3804235801b03fa1794301886925a61564280884511ca1c343808943110a1f143d0809d11fe04ac291966f16160cf426184850e5a207a2accad715aa4bfc54f454d95922bd42f48942875f13dc1d78425293a13dc1d784c583fa38042ac846a875f07fc0fe801b15462b2457985e908360ebc4bb96671d322b6472e8ab6875f11dc5754383879e19421a6c6031cc621a21a1cc8f2ff61312019c30f0756212200dc5c900360d0c019978e868713dc019803d03f20e8400d81ff0a9a2dd45bb8b390af2028426087270c0626c419e886917022de441995452d8d0d060fc803d0742219c43492cd26ea07fc2a68b7f16ea0de45bb4033806613dc019834100360e0c0ff8571064a05dc4b185b30b4e16bc16e844d2cba070cbb681390fb614dc29c834309160d34204827f135d0e0e192834102ee00cc272844d12c6169c2f480d7003618041d786490dfa4ef40ff83828dfb07fc44c8c468c9307fc44c8d0e87072264681434183ce006c192834102ea19241c18d8509591b8e09c87e08c9315049fd44ad83fe2fca1a0c03309ee079c00d86010c32374c1a083cd07fa17a434e884f0cf61b9417d93fb0eea220c3cf88cf259a28321d9c89917c50d0600d8dd303ce180430c834127f612b21a0c64903ce180400d861906820ecc37e878d0eea495c1e28bfd0bd221c21a0c6490036374c300801b0c32079c1fe869d0f2200cc03d87db0eea0d0404886e28eeb07fc50346e3a4ae28b490f8455116e56fc5f146498036374c0f386010c3215c4256c5e9109e0ff60ff8bfa868318043c880a12091046609a80ff80f20702051d45f287612f2019c3250036595c0bb844d2cba03fc36883192cc2028c1e695d302c616bc06c8ddb025e08ec16982d5006503fe00d8119064a595c0bb844d2cba03fc4bb4119864a595c0bb844d2cba0d0207fc01b0bca131c0ff9792806704640dc943d195e00cc1af40c592b637aa00dc32501fe1b8c25692c7088a03145908281003229944b185a70b5e035c210951d27e6070c30087e50f12006c1fe81f90e6a1dd439387a311322dc21fecb992d8e13dc324401b87fa237c2cc87172d8e006c1b08db33002202e27b8b188f47487494886d91afd1dd65a08b9f16da218417d8729244d12b607f8775258e07e425681fd29011dd619280ff0dc60314b338211007a07e43d184ad913207f453940c5864a03fc371842127e61804a8e878907464b1c0f387752f7a03142568deb0e5e22cc3d285792b45031601e8755018a5c823aad5bf11661e9433d87290ea903fe210832507a2202c07f487f83fa2aa243dd32d2a5d055e1da945681ff) (ReplayFast.packedGroup 6 0x2eec21283cf27e62ea41d29630803b079c00e418182923caa070c1032709007602780e1052a060400d821705f60f0433d8495003a04740c0804f01c20a5471c829d084a006c2ef95ef26a6165410b83cf04ea09dc28384af0a6e14d40d38713093509de46e88e10af21cac8c6427583fa2a2a0b6cdf91fa10386027816d01c2060408e8c270c021e24bc2885b17d905b60b680e1003618043c4827529ce4ae4a7287c082db04740b683ef07d6038400d86010f125e1413a82232f864cf416c4275ace606020e6ce051c4a580439096be82db03840c0811d009e180446c8e39039a2f3a070c181023a0074027801b084a177c0708311179a17a41398e6f17da0f3caf78217078201ec2ca81bf22de05ac2bc8c1e81c304742128181009e4fcca4e83a3062217a420a897317da085c18795bf0e5239bc21d80e1116222cc13a82770e0e1fdc401833506e608bc0b64311803a060408e84250bbe006caf784f7009e4d4ca448c2f0fd238ac35d869d17fd060600d804f17be047400e818117c21ce445388870d361b920c0c5df03022f7c188843d087e0f9c27b8bd4862317a421293f3293a0e8c5e8867b2b7e390c45a86fb110e1dec34686e4803b0074027831103ce2ed2188c1e706210cce996899e8623013c00e801b17561c24375812b06660c445de4333809e006c5d5811d084a52744f78bac86430c845ec401d809e007419981e706d90e9638e8a48866707f40f3801d009e006c5118a8915321c240958470862316844a1429d83ce35f214ac1e70f3509ee13d971f051e403213dd1891d1a485a0c0c1e703fa2a2200ec1e704f6060400e811d009e0a5403d84150ae20a7447181bb07460f3c08d8be7061e56fc10b9742853b05240b582a117cd0a562be801c84f7079c00e804f2c29060600e804f003615f4199401d83ce047400e86010f12013cbc285c900360e9420d83af0302085c986889f04f64b34adf8be6803b079c08e829d003a0f3c0b588e2803b006c027811d0b92007414a8c1917ce1ca418842958e1227c409582950b462f9214ac8690fee587a00ec42517be007414a8bd0803b17a41e793f3003a10f214ac72905290ebe60d89f117dd0e965f08bd9164a2f42190cbc72f062f9a14ec1e7053a013c00d83a50642307c050869d145a222c6e643218b8a013c2f28321109e3062190c5e50b8a0c821d2c5c517be2f6c2f2884e8667079c5ec429d80360a74027833303ce0e9460d8e3918310e961d284f718050e962f2839f108a21a4af8433383ce2f845ed8bd90bca375a14ec1e705390c261d58a20853b0a7408e84250b9252740278309183230545f3872b062312146054309823a013c38485e9061227bc5f443098e1210941cf88450e4e2854449875326a2269a14ec04f0036079c2e48bdf17b61c9c14ac48517ad0916086818283e70f0410b82f91bf906be1e083368303006c39c87650aa21c2c5ef415d837e0ccc0dc414782ba051a08ec04f2cae079c027811d175e2fec27b8dd3095a028456841438bd2180c43392cd11a612b208ec1f3009e0ff400d80b90c02186425684352676136445c40e1ab7e4d1cba740b983fe079c5e94083828a0714a154043891614eca7e8042809f013c0d780831c022372041c1fd010609140d7804f12ee02e42e4801b030217f40b294330e4616242838567092217a4b2f80bb2cba3a6421784c50f0222c445a92d30f4e1d9c18484f10d8e13b455c40b9848a06bc0278977052a020e041804f088e06bc700891926ee0b0a041c245009e06bc00d89772cbe02e40a185890a0e17f40b2856700c20384b5084cb010639dcbb140b98b12141c2fe81650ace113405c806101b204720a1c5890a0e17f40b28567286619bc0e18759273613240a196a0852b17f40b294330b12141c2b381c30eb2177c2ad82952d12051c030808b10210a562fe81652866070c2c485070ace177c3ac855b0cde1ccc31284cd0116597a105c30f074a049a0d7c20b088e18041c181fd0b92186c0278add035e2b92105c5c9009e07fc0fe8aeb15e606be2bc8e58823b0834b5840cf935204c40de404f848a034c00d84f7009e033c10581ff052a05dc08e8d15189a265421f81ae852b139468a8cc9189a53ac68e420b809e171c2f2820b117605da105c5e5019e013c2e384f7003613941058295117630da14ac5e50b8e579c35080a1114e20d4b3488bb198d082e2f285c711763312067c04f019e216c0bb40cf819e013c27b824501a6006c4b18a650bc6052410582a1187d082e150886d19bd06be1398294819f013c6f588b7107e17942e38a24809f13dc12280d3009e033c0ff81af0416047608e854c841734546268c8b087e0f9c69641af89ca34bc0d78d08819f013c27b824501a607fc2e4820b0622598414e8163019e051c106801f00ea16540dd43118b92179418887270af2148c59383af086e3482291cc89090a323a188cd190e4e15e42428d10841713943938579041606bc69184851a69082e2bc87271a0a1214686411dacc20a740b183cf019e051c358871a809f13dc12280d30036186c2e485e9087607fc1888177061e148c2ac83ab0e5256fc73782a1116222cc45a81490f8a200c3d393c706e602ec027811d1862276c633411d8416105c050827504e6073c08e8ca910564fac276455998be298c651452398aa)))) (q (q (ReplayFast.packedGroup 6 0x252c71b417b815a4d72067c9b5019d05de13c975282eb5acca4796a082e717242b78afb158505be64d86bb192505663638b8682872b940fd8d0c827b2a6c09e8bce81a7077c069413d818202f4609411d9622240c572410b81323142069c6f7158903462d385af00821a8c29b403d80ae05ea004c4f703ce013c0fc811d067600f40048b29165e20342f28b330c06219c43492cd26ea0de4595400981a6047402786010386111c068817701ae29940a1804f007a07e4004801b16be2d8423b8b5c81a3013c30080d10286034453280d7064a013c01e84470c0205bc5cc85990ca20f5c1c383270fca2622068c04f03f20cec01e8b9901a2042a08ec04f023a034c09e844503f22ca4599803d165e17942e286010dbe19443018727074621ac3d295a2827b013c300813d02871e24b058158827b04f453280d703861114027803d03f21804004865100360f5c0a18b60827b013c3008325027a056653280d7088a1e24328951d11ea0f5a09ec325009e17240fc89630b4e299406b81c3088a00f430084250012194409e83d72bde1f940a193531681050e532804f0b92111430086510386035c21282df12c616cc2d385af06fa0e1c13f862f02e61ae424585370ae238f209ec04f007a07e45cf948d0e4e22646bf8b710d720e1c317411d809e17240fc810b023a1af46ee89e0823b00f4a4680d0821700f40fc8b5516a22d3c73d81a881a7013c01e81f901a607fc5bd40d3809e17942e483411449002613c800902b1034621f803d03f20e843018867259a2c9ca49878081734b4c3e2841f1b7e073c3468091294902a638e83a51799013e0f3804e80df19ec949404f803a013c037961b09aa51ec1d184f708465474be681850c021e2405480b917a22f7c5ec857d099102e62f485c901a20c3c05c95bf1832300460588b1116622d439482a10876226435d84c1100e200c3d3810b0af20dcc2758231111103465f38be517da1c242be89f3131901be00e804f09aa03440ff8bd3084e034c5fe807b0c021e3408e8be32b7e22c49698dbf0d1a4c7420f852717ea04e42ca88b310061ca437181bb074605241bb806f04564fec4e0411d879a0acc4898ec281a7007402784d501a207fc5e985c90c02087cb0c8a070765034600e804f09aa07fc0688bfd0bd2034c6eb8bf481a707fc00e804f09aa03445fe885b17c64c54454883f0f52105c0a38595003a013c26a807b0b9213dc5f88bf3075e4fec0b581bb023604dc0e78e1511f103460ff801d009e13542e480d117ea281c38489ef17f60d2441c84c481a3007402781ff085601ec2e486010b2a177c3c8936f0d1a033426a832501a22f8c1e9813c81a309e422480090df2034406a820d06fd02e6af887ab14dd013e0f380b9087a10fc2f4801d009e172438e83bb116a22dc443883f0c0615e40ba963117bd02e60f385e901a6105c00e80b92f9a01ec2e4811d087e050c38e83bb116a221cb18978317d9050e21f85e91c021ed41dd88b5110e58c4bc18d2c823b17a4192801d023a2f145e68bc10d76216cb09887511322f3c13888b50afa0c8410288870cf6296208ec0e51c02154c39a87b512fa479c7eb82512469034e2bc8541003a02e4be685c90b0210fc21d83428173079c00e80d301721744069801d009e17242bc81ff02862fea069c11d03d20a7421a82250bd210fc069429d83d217240ff8579087e1c9c64d8485192507a608e858103fe07a4112cbfb17862ff4199931483d317a40f49315113e4b3406986690f0507a627b8d5703d20a72069cc9d192e216cb3380d31bae341a08ec1ff023a08942178a3d2cba0d3421f8c96869b15e42f285410b92180c4338869259a4dd4256843f06f2326a112c58103fe007430087911b7617a4072811d0b92131c33483bb116a22dc443883f2be2180c1a683fd27f61534112434d83fe0d343ba43fd81a658c41fe44c7898e2f0c64d8c931706597a265c2711cdd132600e947b07461d52262c01d09aa07fc0f3811d17c600246d58bf2895b324ca1a8d44853b352c64e89db1a81065e1e682b28303103417595c6827b0a840c08898815309e409e84452afa586cbe685df040a1a343b580cd0df2227408b80d101aa0a74106973b0bfd0296248940c80df029413c80a9295a065c4fa806f2f224b12062c72f0189004e2ba8012892b086c41d447181d2206a0bcc3c302f111b62249478886f10843ab406d877a01b220dc5cd0a49053e2f7814e87cf5e5c2364295852a4f521d7c5c50b450db62f7964a815302a43dc433b8b86039a19ac4e506250c8e0e18926862310f46414175864a05d208bc11706450a763ac86a484ef17cc32e42758d7618b208ec6010b9207fc27b8621003a135464885e91a7e390445b883f1a6e168c410857901a634ea05cc0b9009f13540bb401d83ce09dc08e801d0b92013c00d8bab177a2ec45d98bbb082e55ac13e889f114a229c45492cd0ff220d4443883f2bc2168c0e486bb264e4cec96b86dd07c6097c39f833a823b079c08e842504ee013c00e801b030a2eac2e48bb1176613042f3831117761aec14e88b3116a22dc40187a7110e13ac13a8bad061e0eac150872908760dcc32f8889021620b214ec87520ca0a72188c01d009e2ecc2e485790b46219c9668bbb11a62eca14ecbad2c422ea213bc01d009e079c27b884a84eb) (q (ReplayFast.packedGroup 6 0x79433244c78baa2e82262c0bb0fa512b62a886990ab51236aca89cf229a09447c444859f9209448ed43fda6d64d6c2c143a5874a131c5ef83fd1a0212146d68cd6890b0e942638bdf03ee2d94aa88ccd0862121467c8e992cbe321405d81fb0fe62b52242c1f716ca11442a080b709190ff61d284c507fa07d45b243fd87fa2b5425683a5098e2f7c20f848519e63804bec8b8919f112162638bdf074a12146fd47f399d613e4363954919c50026004973088a7002422941f1801207c202dc00900b5039e00480e68fe300244cd47e58012380a3f0c0092ef10e3e004838e8f9300243f947b980123aca3d5c00927911e8e0048b308f3f00245a1479b80122b8a3c1c00915811dee0048c328eef00245e5477580122d4a3b5c009197d1d9e0048a5a8ec7002458d47618012365a3aec0091ae11d5e0048af08eab00246b1473980122bf22c1c0090b051cce0048c8c8e5b002466547218012345a38ec0091a151c6e0048d328e270024587470d8012305a385c00917351c1e0048d268e0300246a746ff8012363237ec00918e51be60048d7a8def002460e46eb8012354a372c0091b211b7e0048c048d6300245f546a780122f72352c00917f11a8e0048c228d43002454b469780122df233fc0091ab519a60048d3c8ccb00246ac465d80123102325c00919c119260048ad28c8f00245b1462d801233c2312c00919a9186e0048cfe8c0700245ce460180122dba2ffc009174517f60048ba48bd3002455645e78012313a2f2c00918f517460048bb88b93002463445c7801231822e2c00918ad170e0048c788b63002463745a38012360a2d0c0091b0116660048d768b03002468f457d80122c1a2bcc00914fd15be0048b1c8ab700246524559801232da2a8c009197915360048caa8a4f002464c4525801235ba291c0091b1513ce0048d3089e300245c944ed8012303a26cc00919d113260048c24898f002467e81e3098b13ec56a4493847a0512242c3fd092612145ef449395aa124c70084ad83f6335a249c00919fa55446668919091a335c7088deb11624b4c0048cfd0f0e34046df868d15aa33ac27a8ce30ec2283c3b78c84891b07ec56a448583c62b521fec00909f633f21f0c1390e2e14e21edc3db07c20ff412691270a8e491a23bc26304ae454a21ed1db2322092492e440d8b2214ea1fed1b70a8e444a1f0d24d049a46e21edd16f293645b21dec597037d0eee30684bc87670ecc12f82651b610ece6e2825d1d610e869f083a0875f4cfc0b5946e87431b9c881437f8b22531a1bec00903ee039a1bcc37703c62bd2151d29f26024a92052c8b70faa22d43d385f501921b1c15180a509e50dde00484fb1ab5008e3ad875d00450bae17782eb15e50d261f594a286670024b7f41e78012079c64642f786660d22166c0092f110a360048bcb17d62f745d08c2485170a2c146828f20110a460048c4f0e5e31ca142c0092d49060683292c3030102de0048285016e13ec02d8cf71b260ef498a889f11561ffc40981e5059a307465b84e514ca34ac0eb9770816f13ec14280b705220bdc53042918012016c1418cff086a563c49f8b67117233c46708813052202acb7382cd062102de004805b075e002405b428586ee0ecc1428009086a0de41be8d9306fe5544a858d2f03fe32ea1bfc1e518410df60048379077a1e2c21a93150baa227c42c81e5259a0bccb6a8d7b0dfe5544a858dfb06fd0de600483bd081a10d43938a612b1e0bcc45888b325a61e941bc81e509f631ec65f84d518490de638287630db61d42142c00906ee0ecc3c58285188207945ee84d516e60c42142c377076610d414281e517b65544a858378850b1e2c21a85ef06fa0e8427c8dfb05090df621a958f11624b4c49f956b03ca0df427c8dfb19b90ece1bb84fb074a00241d98d9318e64c540f2889f183a4b3426a891d196d0ece004840d086a0ebcb7d8c7b09aa256465f43af801210d4b7d81e518490e960048cfc874307945f0437f996232ec5258c8a86f30de4664437d89f22f521bcc1ff19010dde00484fb00b50d361a68bd90e062f821a6c70515290d267d780f120e10d0e1a08b151b6e49743a392b086831bec4378db725221d3492f409b8012026a19dc00923ea47dc8f890c526d6146c3fe433381fa03d47b3432180123b8a159d21b01fa3f0a150c2a123ee1d3490a42a18e961d248fa429d8922159a0fcc009179607e4602428599da3394b238cf4844b1aec142421f8bf6230a107cd4b1a822ff46ae8ee515e9080639384412c0d013e3c9804e83ff0bcc1f041fda9421d920fcca0f181d07a61d5973c83cf002468f8a0f1a2d05660048e9e817f00240ac40bd801202fc05e8caa83af0024ab141738d7e58c20acc217189d013e004820115e100766a3800983fe002200dc6fb03ad002600e800903f207f45408a790d765e3cb86844703f207f42e4856f08d6083cb3385fd0036079c539401d803a05640b9898f003a07f4027820f08d617240f483db15c907a60fe804f003a083c23585c90e4e15e4242889915b905ce02781fd15d62bcc35d81e882b307f4027801d041e11ac2e4817302b215ba0f4c1fd009e0074107846b0b9215ba0ebc44d03ae076c06c80db0b5e169c51a41e783b61234249416f8cd205ba0efc279084e232c33282a8835329944b185b30386) (ReplayFast.packedGroup 6 0x107c004836f2f0d1abe00c978b0df1184697f88a90f52175420f86110a9a4b1c27284d909e2048427b81cf01421d52308d6670df24bfc44f92cd262517ae27687770d7e1a8a219c5ff0d2e10cc278442d885a0f1a0c7c5eb0342063c89b45eba4a20644894410f8a66043ca3f979c8a4b1abc92545218a8a151c89e44d1a37e093421e44a98d3217aa216c6bd0d76327a207c4030e290b962bf82e487bf078407343c78a4a0f7c1e383e583ea039a1e3c40f07ca0f1c1d243e587ca10b223ec1fb001510b62928d3f085a38042548c06885b149469f847d1a3258ec6b99551085a301a23ecd6b061e134460383ab08f9134629284a983c60f7a23ec5251d125f62216cea91ad5103e69f83e58a4a07ec1efc4fb00150f1e1e3800b03c659fc60343c789f61492061c4fb00b6148c49f876080db016c3b0400b878e17bc3b180c31532002c58f8dad15e610d40368b110bf61044393958f11664d84aef814903b611344ac8ac2878f1d8c0058b1f01862a641e38dad15e50f1e235847d01862a6474c80c31532599c57284312cbe02ec3b18b09098654ec26084f515fd01b63b1800b163e176c3ac80c3153217ec0e1842d09522bcc0fb8a8100da11ac28383df02ca597c2df856701166012036c76301862a640058b1f085a12a457981f7150201b421a958f116220cc1e383a50e2e5b1c09c89550d1a14ec57f847b0ba6569458443c78ec6030c54c800b163e10b42548af3086a563c4598803078e103cb5c85ef03ee2a04aa88ae50e5217ec42f83e502923874561440f8ec6030c54c800b163e10b4254841115e50f1e0618a990ec60ec41e38ae52aa22a02036c76301862a640058b1f085a12a4579806d2aa211f2036cae5155e1d8c0618a9900162c7c21684a915e607dc540840f07be233c561806d0749103e572876300162c7c55780c3153210b42548af30762103c23597db2d7112a62fd8960885b1d8c2c98a8101862a640058b1f1b5a4f321efc0c315323a6423e400b885a002c579876301862a642548b111b8e227c96684d1150255441ef8ae489a3002c9e644a98ec6030c54c8dfb08fb07dc540442d80161d7c3c542bbacce11aa005c00b074a1c1415d8a81078604842ea842d2b422b92216c00b074a1c1415d8a810786030c54c966708d60d062bd96088017002c58880c315320aec54087632fb20524963857f05ca2b92005d2c715ca1d8c20f85d5068211ac00592d90df61d9444f92cd07bf5454584400b8ec6030c54c834108d6141c21d85d7083e384405d84470bf6070c216813b001608440458b09098603942df84f50be65454a9d8df315fe1344964434185761d8c0618a9906ca175c20f85d52fb2384402e854103fa05fc37d810d022a164429c42bb81862a6422382bb26460e9215dc76301862a64aa88ae51c0211ac0e8c41f0baa1c140fe40c383a2030c58f41d186820aec23581d1084a0f7ca8e8ac287bf07443b181e1150258ec4388ae48187175415d846b1276030a1a0c2bb08d6074406187630f0e3aa458f42bb83c22a043b181d1018617e4063858d163e5bbc98a8ae5113e110c1e7816b03364b340df883f1be907460e893d8823b0f0c15d40c78bf216344b040c383a24f5c08e8af30186031c45892d30ec609b458f83a503c254bc5408c451621047608e8ae515e6030c06388b326c222c4969876304da2c7c1d2846b0e6a5a1458881e125ea2a041e881390b260d040e084b30a7504761d292c715e5031e1d295ad018d030e57983a5018604746fa87230e522b94462816b11f904763b180c30bf21bec45892d303c22a042c6896125ea2c7a063d2c715c9030e37d876308d6030c3c395bb2a662c7a061c46b0e4e1bec22085f7074a170457293a510fe2c7c38b8b11023a0db4426936110a2211445986110f0a23f42ba8501074a170457285f711ee58cc22285cf15864c2425485210f96030c06386c50d8204a408f847d07bd21fe57295332b5921c63e58b0890df0c1417d85c490db299406b844700b621ae3c4865111ea118a434c44710cf1e246f648618cfe07dc2fe485b8f1e07c491b45738ae64bfa219c413121907fe21981fe90b31b6c91b484f8abe28242df42e5876e0b92425c5e500b617a215dc5ef0e4e15ec15d42e58e5210ec381832b1e420b9444848498bae248a41fc723006208f49d6483b82be04c4b1e477da6f61df412148398bfe17f471c8646906b078c358482b9d3213648bc89189043078c353476983c617422dec1e3013516d62ea87688b5b078c36f44e383c613b21f8d6ab10c509f62bd89a0847309f45d8869b181103367108c0680d337c470387390bd21a743b140218042033434680d5080607141f8844500d22aacbdf82ab015e08e42da8a0300be206410e93d3104101a60e381c301be0354066868d00be0154bda80691056381c0c980cd0d1a16f42d68df109c612bc6cf482b8386372a40cc8191056000c2da430b8d364c0c97f40d587e2111422e830b00430354080802086170f440e281c707aa0c2c00f805f1057206470988219b3e316a40fc40100ce0d62173c2f505ce170a40dc81b00b65cfa40dc6a1103e206c3f8481fac36372a40dd3190d56108c13c96e0851b016c26483250baa0a32408c4d90d4e0324188480d878a1ff60ac87568fe7016c3c947d38992079433f455b8d46))) (q (ReplayFast.packedGroup 6 0x1cbc33295c911624b4c0368dbf03ab13dc3dc4023804615440ea823b8cca3a640f286a283ab008c3f585508047008c05d965f0d4603242d04023856a002401181d5056a039402d823b0cca1e3c2cf423b80b6588a0eac00b05e219947008294804708ec0118e010d460ad40c084f325ca22d445b87ed0faa0b2c0ea80e506d247ea011c23b056a008c02d81d284770ad400441818476074c22181810ca108ee0c0823b057f110c328423b8ab619940fb85ff066a199405b96670ab5074e199800a8303074c0c085ff03d707dc332418183d6074c33283cd074a056400584e50b4206042a841eb8ab6074e1e785ff03a6078435141d3879e17fc1e583a5074607d4005802d00da599c2a887050aae1b920e6c2d3071906d60da8664837309fcb35808f05ae4cf499f831e83531f8c0f541478c2e5fa209bc299287901d638287091b1d00b627d802d057e01d2016c07500b600b496387892f0a08ec0e684650716299206bc3c10792191a04dc6ef119a0944365407581ae4b1c02d861b0136108c2f28217005a06e41ca838914ca13240f085fd00ea0f048b8915904d601ec7c2407580b60e5453284c90712186c43e83c122ea44243e481d3028e418470a8075026e06a20dcc09b07de016c01684450d6a0b6426481e10bfa0f3c1d7834a81af026c211805b258e186c01694e729e24ae419380d7099206a416f8f9683530e541c481b90bfa0efc327409b80b600b4222949d08ba17f41c58a65014d00b627d805b01361d840d484c9005a0b7e1e782de814f0784264409b805a026c3af84490e2a4b1c1e7875f0f120afc0e680a6866f0dbca61824712e907360f08587039a1a8a15fc75f2e7d08ee32385ff1c721e7a0e6ce3911dd029e07386470bfe1e7c0e6967281371d7c01683cf258e050435b80a70476026c3e482bf066e18b215fd2c70ebe1f2435b83cf0282048c881409b8476029c963875f005a1adc1e781412a160afc04d83378242440a04dc75f0d6e440c091809a857f542c11d92c70ebe07841a6423b814e4b1c01683cf01ce13e43af86b702821f24323953f0e15029e27d875f0f11026e0f08bd8805b029c9f983ef2a3602ec22483ed073600b421282bf013608ea16fc1e10bf908ee0a48c2703aa1f5445b95bb1b2a05aca7c41af8fc206ba04dc4fb014e4fcc1f7802d08920fb41cd951b017608ec205947b258e05243829315113e22943e787f903aa026c2e883c12c3e0cdc09083e30f465bec0b586f6857f08ec05393f307de546c05d844907da0e6c0a4802d084a51ec96382bf05be1f440ea42df85be38e45d942df8d7619ec38283c124b65be493442bf857e1aec16a8bbd05f60f048fd42bf98d6085c17d89308477029c9f983ef2a3602ec22483ed073605240168425258e0e9411d8be105aa33b211dd2c7074a029c9f983ef005a51ec236823b057e2eac5eb82fb0d7619ec34d9223290e48aa15fd2c7074a029c9f983ef2a3602ec22483ed07360524a3d82bf187a0b5696792e2857f4b1c1d280a727e60fbca8d80bb08920fb497f889f0f9e4b34a77428b85165aa2053c449258e4fcc1f6842508460e641cd82d5064e12ec05384f9057e0b7c43688ef1072161c10b83bf024242b22c3c1e10d4d0afe15f823d0b0e041a25dc4fb097509a62e385c522c609a48c745c584c6096c91044bba58e11249f983ed07320b542118327084a1ee435986270b8a514425d816c8b8b0c9c3dc86270b8e01ec2e245c7a3f2496412f91728b8b0f2407345a380321322294c195031a429a0c3cf75030e3dfa085c097021512a639b803f25b110cea39860e87431adc0a083a086d71614460836b2af50ff621a843f0a4d0ee6091862c86f707d4300436f92f646d2196c51b07f906d63fe80198352016c00c800901ca216a075c427055a290415440238f1e5cda00cc32d0046006407585c92daa22c496985290b8d03ae01181a9089a035c19681c3036a135413c933d267e1ad4075866d0aaa0dbc40481f708660ee4323436f9c6202b41be402383520cb4011871d003a21d445892d32ad60dba011c1a9003217140da844d04f21ad4336832d0baa135434b805b0f1e070c00e933d271e008c4048625077e048427b86690d3212a493390fb012248bc156401983520cb400c801d05220dbe27b86688033006406b832d03ee4bfc44f92cd2daa13c437c96611bd61602196c1a900b619fc3c9832d16e61daa196c05b035219fc2d1832d09aa13dc2f295dd0eb90cb602d88608353016c0d4832d0e3610ec22388670c360c3c20b85a310ea22c41f482710d762c84072876b0aa61aba196c05b0352111c433861b0d7a17942d185f30d760dbc3b580d714ca139419382df065a17f21b7c2fb056a267407280bb064e1fa20d4c36f01ca00240d4805b0f120bec91b436f90da06a4141836f25fe227c966829110ea13dc39042918baa028425441a9888e016c36088670eaa18440d48963003229942f385c90dfa19742f181490d760a44187841f067e0dec138822b0d691d5602d84470d7a1dec38ac0d710d62992360c05b056a1844b3386bd0dfa10fc3c485c12df6197235ec05b1b510dbe1b785c88d5f0bbc79246118ebe1e24b94841f0c2217243bd85f32b52171e27b85c68c230dbc97f889f259a419443a873286df0dbc308858086df1abc2a6827305d2) (q (ReplayFast.packedGroup 6 0x8b422e88e10301065e09f872d018a044c0a58e011232111c0e18013084610ec6f5872f1166200c0cb831108ba09e43ef83a309b202ec0d681db0b6610241868373045624f435c95490c9606beba987f0835b111c211845d0746380406281131232004c0a48127061a0c8c3f8419785da08b4a4a84d88303075c8d9414b8046044c00981e3027e208420b83c1060e19ec0a582cd04f2263c40d88350b5a0c3c72b80990f8e132438682050d1a006c977414b8226004c33d81e3027e20841e082b5029620d41e780e3015617ac83c942320f5052e15a811300260c1c11680ab09c61afc53b413f8226586c00997cd2cfe0b3417682cd106a02ac4e984e2824713b483287768227016c3c480c481b712b43b540c5818a004c21194e300b65ca4a8e846507a2036c18887770e665bbc3b540db88ca0f4402d842329c6036c067c0cf0e35036e2118463085e11941e8951d2e52016ca7180db0992271c30d40db82261a9c2ea80da82275bbc14640db8e522e84ad684d9102222cc45a822d0d8e200c3f682d112dd033e39688950b01031621194e32e52547416682ed106a1ca4089401b8e5210ec1d5830f259a1ffc0f488050efe0dcc3bb82712c89004e00986a12fe6372c00d879b087203142b780230eb210943f28df5116222cc3fb88030f4a033c3c184452646117432483a32aca0b8c20b830f04de288453786fb0ae20dcc138846b0e2608ac2dd85df05b20b5c29c80d513921022067c01b00461a2c3cd40c5883e175400d879b0026372cbf986a12dda56b432488b108420f44969952f0eca27fc389401b8026372cbf986a1079e110c963845d0c920fb4212856f08860f3c98a889f1d524b342358df5002b05aca764013802a1d5c208801b018a048c2f4879901b61b442d980130c92065c18940138eae599c23586d10bc6004c38980cf0f060bcc00540cf82c616540674123818a00543ab841100460bfc06dc80d0eae599cb5c846a8037006c062c0150eae1e6c20880c50015006e00d83cd0c9200543ab966708d62984049c3050015006ec078015888e006c3cd8015070615e200ac01b0f36008c00a8713258e1924049857d0d760aec43188b111664b4c3d2931504fa15bc37d84252e35024e00d879b258e19241e180230f12024c2be932711661e94b33846b0af6568a049c4250e4e297c235401580361e6c01180151126024c9638648812715fc384897e802b048c2e78185108a4b4ca97856f002a192470d82ba802b1d642e78513088e070c4c983cb002a1bec984846b2d12052cbac82d328d900561e58319084a1d6422381c308d25b341ad96cf278a04fc28f852f0ce200540a381ac802b070cb4481cd0029006e04980230e5210ec3c088b1116622d496987a5110e006c2358e010afa15e41db86bb0e520b8c33d95650afe1bec38996a10e7255ac2b786dd084a177caeb401b812610ec394878111661e9401184470d161e0c06d967f0ca219241d18033061e049c3898149067a165400d40db887615e41db8684818b1d5c1d6890d0af901d603a83a481871c5cbbb40bd8b1a06ea05bc01d03ca13b2055c0bd0eee0304276409d83c61322049c5f30af901b604684088047008c0369421001501b60c084f3004617fc04983a9061e01b4090950c8127008c2ff81eb074a024c005805b004617fc0f088690d45024ea1080238046024c005809d074a0f44199409d8126002c0ac818109e6027437280930066148c3958417061e002c74b80230746116421d85ef1bd6049c14a97832c2622cc0a493c70aa209c440181db0176036406d83730b5e1684106822b05b21ae4aa4894f078d027604e8e0101260a5204ec1d3012706042798093074a0c3c0628551012608241d240938126027402d8023030213cc1e88793015602dc7458550816f0604279802307a21994218806d083e016c1d1809d012602ac2ea92f903aa008c1e882de815707c4317855a8127039404980e5013a016c01181810dca02ac1e886650f26079406186a312c6299426a82dd291216bc2d3823507ce11ca055c6e501ca027401183a3030213cc1d280b70cca02ac26a8ebf098a1a8a055c18109e60e94019852300da1c1420c830f01ca016c01183a30fc206bc2da87f50f721ffc0558d9b0d4502de22880b684271ee415e40c580460e8c0c084f301261b941098126813b08ac01183a3030213cc11d86e5013a0314109c18109e605240aa8a650d45027611d86e5030213cc0368551013a199420982128477016c049809d0f1e008c0c084f30e5251a4ace8009257d08260368181098e13ca04ec05b004606041e887891d0e533c42087d6812701b4011818109e63a64351823b07a25bbc1d2402380460a5400588a30665008e165806d00b6008c372818109e610ec6f588b10f8a4b4c04985512c3651ec1d2841f0b860c3caac85d51b7e4bd429183e90f7202ac14486a3039e0cc451040938596008c372818109e6024c2e193250b42111c3e586a28127060427980230dca37ac45a87ed11624b4c3e282cb00da17bc21d876704e610744fe85d51b7e4bd41f4885d0d3e1a4c37d830d062e0c541d2842106ba046c09c81cf0a46024c147809d0a02082461682c70592139c362879c85970b2c02d878f0cca0394004859f246d0b2e16582df89aa156a165c05b00461b942f7818109e6) (ReplayFast.packedGroup 6 0xf2c23f81b703f602644a9809f023e04ac28d8bd3079a2f8c00085410e561cd48234001879a06dc0d58ffd00e601ec0c28977295a1ecc1ea80012031027e0b7807b036206dc1d783cb013201cc0d583a31fea14642ba8ff912ee119c7f6809f079a1ecc7f7824d09723fda04fc1fb17a61f1c1f18bfb04ea0e7203fc09f036206dc1df851302de0ebc03d83cb00e601e413781ab0aea25dc03f8ff30132074c0948399151104a685083cd295a109c54587b3134642dc1b890e92a8642bc1a8821d21ce1d24a258eb480ff01ec4bb809f036206dc1df807302de06ac0c2811f025204ac0e4851d1ff640f4233900b040e05440fd8bd3079a52b43d9807f17c505460d58ffb00e606dc0c28a89079a52b454587b300ff0f5480b800180fe08bc000409f836206dc1df807b00e606ac0f181e50aea25dc04f812b03921474564903d079a119c3d9900b202e091c80e409f80f606c40db83bf035605bc1d783cb0aea25dc0f181e511aa01cc8508ff30142027c04a8aa307c20f340fc87b302a6054485b87970462208c24c90e109563ad412990c687c309bc289807b075e06c456483998e12439c23386b70bb655c447882ac84570e641158a928733078c1cc43cb802205d60fd8174877f438c81b43b9888209d21d7c4f504dd0e9e54683a715210e6e546841115220e8c1cd439d83f62fca1ccc1fb17e905be0d5826f073a05bc1cc830508f90eb655a8abb157a54d4562439982de07ec1cc43a788220e6e486800a873306ac13781b1036e0e740c285fb03b611349e184c30962129c25c90cd223a4864902920f2446151c196416f836206ac137839d0bf6076c22693a3073213d49ff816f05d70b7c1758ab682df076c22693c302de43340e49024873306ac137839d0bf6076c226902b274509be13783cf00f60a22137c26f072b01ec009432f92660cba198c33122fa097c903437ba3164744123921a86634714901824722f509be1bd80e90662013c1bd83d2809f09bc027437b86f60e3e18380228707030498a865c86f703a41e880c12572004c0118e9708b20e3c1c185bd018219ec1e8865d06f6004c0d581b7036238040ed86fd11c2075c2d785a70066489c259843b04ea14dc2cc438f80460f4406092b906f619ec1c18217071e1a2c188438f80263a5c011882b0b790e0e33d84b922c10dee198871d01820f442f392b90e5a008c25c9352866307ec009431986620c62114c575045108ee2e6823a830f14a40c3410f821a043a1b5c405081d01a63468068856f17e41b540cf819e0ada1b9c5df07c10bae17682ea85ff061417f436f86ee2bd2137c05b04dd0da61f9881e86bb13ec00c41ef8bde07ba09ec5ef16d1034e069813c866b24644bb9639058508ae0f28aec83f3079456c41e983ca2baa0c5c1e317f505d60f18bf081ab3a5c009401b8d4e1ac43c880c10ba2105400d80d50be613b206ac89f0d621a9c1d5830f08761ca4b09878104e222cc4018373045605d43d1931504e2224444186b10d4e0eac394802309921d6402d87910026109406085d104e61ddc22282d705b2035435c840903d2045c36f95650df61c2438685952d3d05d6358872908760eac18787811166200c1b9822b06ea1fd40c2833503160e3c01184c90e12016c3868791002605d436f84ed03f2551c222970a866b1ca43af870508321e340c5859b066a1d9219ec41f0baa078435886a726aa0cd600d889e866736242a38545223d0cc629091350a9e4a42193c4f709ea004a18fd1191b1215249084319a26249fc2a49288862f1a242df4315897a13d429943138bf210ca13ac67b060e09d2114c22908361c0c2e683dd108e560a11cc4dd2735033611c80cc85bf0c0c16f42ff83860bcea0081f705e3078454642df860e0bb464d42dd8e6a0d0a168c60f0962522a166c1c11d9a039a165c111022a06be0dd81ae859303940b7862b25390b1e163819f03223dea163d137031a3f02061c13b01850a3602d828c802b00543b542bfacc650f487842bd8e4e11aa15ac1fb0c550a560fb8aa2851f0064011428d802609bc146802306f610ec183867b04ea07d4278428d84de4b1c3cc426f84de0a260ac801284df59fc00997f3019e0f441378e3b09c509f604589dc840317c4100426fad7a0b320c5c43b031508ee38181fc846b5d1cbab4209879e0afa102c45102b107ae10292b303d64b02102c2050e7a1d249524205a56a1cfc94941eb8e864a8a0f4c69d0f61079e3708dde83a71fec70b8a8e839b026404b8c5c835f3af407341ad9fc63f6c2a38fe4832f065c323812b0e15065e09083b883030524172413f8afe2bb203ec4cd0d0e01f2089c7990032223a00ac705262a227c45292cd0f4a04fc39980150eea078413e87772cce156200ac113262a227c966813f0e66110c1e7949d07da06043bb8ea91bea00542ac4181a93a0fb41e784de827f54542a64113a62a227c966852707fa0794ac787770ab2599c2a695150e65033e07487690182372a062c42313790306211949d0226004c09f80c104f206bc27e40c1818a044c0a58e011232004c0c0858103ce1ccc2f686c701820bb44b58271027e5d4c06741818296044c0098553032e03147008919088e108c18783a7030210ec6f5872f024e22cc45a81492df61e9444381db00461dac2d383628303044c009842305da))))) (q (q (q (ReplayFast.packedGroup 6 0x1948b083a70e9e4564197807f05450cbe2a0823100ca457c8b0874322d21d3c8ac83a70af615d41cc870b01ce12242ee832f220e151c253915c865f015c1c5817f273e0772032c06509720eba032c23122be0ee4032832f220e151c8ae84ab06f50cbe19784b91f050ee6118915f0af60a8a1d7c3a70462457c2bd85750a820ebc38580e7091217740328663077e441c1dc91590e9a4ecc8b343bf874e08c48af854706e10ee69d3838b0a1214d2032c23122be15048b493e70a8a441c032915c875f0e9c1bdc37b1f050e9e118915f0a8245843a187490e9e45a48b39159273256521cdcc392b290e66118915f22c215043a4874f22ce45649cc807f2b290dee0c48371894a4572197c189093e45720c4c23122be0dec0c485410a8e441c9c6914704aa518c8ac418986f60cbc8ad806b0462457c1b8839922c256543a484f5271a06248b34399865e12bc8ad43818e9e45621b8c18500960cbc8ad837b05a2459c118915f0e920dc2168c23122be193416885130b06214c9e784990cae0dc2168c6ed05a24dca1bdc32f22b608c48af91690e860dc62579160865f12440c2823122be0cbc27d837122d21514a1c88270e8e45ac42b91591232160c2b5851b034e42aa1b8c18506cf08c4248806b08f612f4331915f289a19f48b385190ada207442b8366865f08c4248806b08f612f40c2915f065e205c40e93cf10ae50e48b486630cfa4ea48b3851906cf160c3a685410a8e456474e83318716441a197c231092201ac23d84bd22be15b48b38185057d0b46146871e857f1904118915f0cfa513430f91690a8a50e441388570b06144cb31828d0e310a8e27a80e6846345ac25a91610c1a19ec011422f80b61e4c8b5420783f6004c228862100320f1a0e2c87b2b1d06de0a497d8836318a40d892450a9e49520d8c5470a4906ae0d59139031a3f120d5c19f03223df2042c1ab010a08aa0b8c43b0d2102160428b2d035607d4549408598321c3433d8085176a05c4af68bd9042e38e460d85db04da381c37a963b2cc65c3c5f394870e52464a0b8c67b03562a4c183870d0f0e0c2c60d40858cf606ac54983070e1a02143c38171178e10fc13a8c0a82e3586c1a686b7018a4892042d57d010a05c45e341ab89f61c320b8c68b17cd05be02d85a30045054e00984f502a5045e2fc811682a7004c5758ae9098217ec54684410bf211ac2f187270ba6002c35d958f03de22c445a8aed100e1e9c27585430b22045e30382a2810b108ca71407f84de0004039807907a206c40d583cf036e06140b780850a82031c03f84b10f6601d435b812914ae126c113832f06f63c04198832d244902160db81ab04de00041e781b107a201ec0b781712fb20714253815303f2116422d85d700f6002c04f84f509620f1ca4181dd2cee045c1ea8409010a022413f8099132206b20fcc849096216bca4141d38bae1e1c16841c580f6002c0d597d909ea0f1c9ed809903c629ac60f416f84de000433d816f00f60f440d597d9036e071447084f5094e12e418c846b058624641368e0706ce598c9c7957d01c61ed4361908c839f0d340f193e0838b00040db81ab04de005c22d845902de0f4406386b7079e01cc3d9807b00f206c425384b90ad6287c52b850f0b76089c1ea80852c4e0c1c9f0832e82e300041e883a50cf600041e883a5000209bc25c817111c2129c27a81b7079e06ac494809f00e601ec03c83d10bf2031c00b8a1f0cd6116422d850f0b7629141ea8297010a079c48f904a82e301ec00083d1035609bcbec81b7094e0c642b5846b17b60ee4673416f80f6000413781ab036e06c403f88e1094e054c25c831882a7175c48c82d082a30fdcb808348827b289cab8412b951a2fcc2778bfa823f02645f8409f838e07141ea40178bf250c42539066800301e403d83af02de09bc0d581b703620f2c00093fd016a5cbc042801703c6027c1ce807f12ee12c40f181fb081a59dc25384b9031626e45fe867b08561c5c18c838107a501fe2eb807e813f07ec0f18091013e25dc1ce811f17fa05440c58be3087609d208fc1fb1372062a04fc22b03f6078c2e9839d0982027c5e983cd17c6062c35d813c813f13042e987a11aaa1f0a00bc07b02de0e6c0f283af000202440b7807b079609bc0d581b7002e08ac04f89770aea29ac56483cd03f21cd4392409f83ca174c2538aeb0ad617d43918441013d005e03d83af02de09bc0d581b703620e8c2eb801712ee01fe258966c802f175c1e584b1081a14dc37d84ff094e12e400b4001896205bc1d7807b079609bc0d581b703620e8c000822b0bae1034b3685370df625dc27f84a70972005c1d381fb0132062c33d8fff207e151c82040178ba6078c0f485f10016130433d83190e46005c3a84001800207940f1816f075e01ec1e585d304de06ac0db84410bee01fc1e681f90e52027c4bb87350aea1c9204fc5f9094e2bac3c085670982549203fc00103ca01ec0f18ac9025601fc289816f075e0f2c0db81b107a61c2404f89770aea1c9c15f90ee813f07940f18ac90e1204ac28981b70362047c0508aa3013e054603c8073036205c44d183d5038e06ac0db875908560e04094c4a70ad5047e0f281e3159204ac20b85f70ba63fd40e785150f9a16940f44001800201fa04fc6b70f16440a000c16f00f60e6c0b783af00f6) (ReplayFast.packedGroup 6 0x13c20b9c1730c0205ec2fe4173804605cc0cb81d10f921bfc383862d0baa0edcad041738b0e07d40b941d1804607d40f08013003205bc45686b082f71c2c38185d50c8e065cae141738032004a082c2a303a218040bd85fd02e61e7c278857302090746963864702e605ec2fe879f09e21c1499590650eea00b4009809725ea229445387f90fce07ca0bdc1730f3e13c4301805b002604141808727268105ce278860302f605ca0bbc3ab059d05ce07385fd020a1aec43188b5110e0a340bb81730ee905ee278860303a205ec300802d0eea10fc96396fb0c8d05ee073841f015a1d7c2118deb11624b4c6df868d02f60abc1a4877504e21b1c19f88670c8d0746009875f0fe106b604b80de832729e40f18b2a8137026c44087be821305f4747844706ba17ec74a41058546008a06fc27305d221da044c2fb0111036689085472425022610b803c80ef081c334407183ea004a030c4b72db9017e02181f500bd014602880610a92153c84040619b86415a02fc303060e2dfa02ad38d0f650146841908b0a8e416a025c05101f603d407e80d900963d047f2807f09723f9c7f0404b81d2033c07e80f500a2012c06c804300aa07046ce83d109ea02d444e80e501523d9202ac0cf09ea01fc04f80e900a202d425c806080a3033c02580d920be03ec07e804301d2038c9ac93df272e1fbc9fc8445264658dc523822100a201fc232845d037a0fcc0c185f9097212c430585bf2cda157c35b834280a303640e0805f03763d0ca1d82471e89012e074804300aa014403880e301be1114044804a80e303a402180d9019e015402893f9032603ec07e805f00fe1194084803101c64f7c9cb84452d7a051422e83f30bae129c30392bb0b7e1cd448c852d1b6e0c6202fc04301d23d2c07187ef088a4c8c523822104be3d0a028c0fb01ea03f406780d901d2017c0288d9d1e821ef47b0803709ea02d4ba3806107a2051408287431ed1014602f80cf01f603d406c80e9013e01fc08484650f0e13d4253860b0c0e018405a86b300a206b4735833480c3033c232878701ea03640749091205e0414b4a405f8972033c02a80fb01ea03f406c80e91e821ef401b84a509ea3d7405a9747134650b4a44951b1ed23d943a3873f0a8a3d6c7b387b507a2031cb7c405581f603d407e80cf01d20154007800d07aa3d0427a8db880ab03ec07e80cf01b2010c074805500be017403081bf07a201dc0388f4503a253541238f4283a33d2c18a87491ea101de02f8003284e36e421180e3127a01dc37841b5836a1d1c39f907c836b42643a6907e8153078c054418b94ae0d0a0c4c1e30699041639a80c70bf2175c28381050aaa13d434141058e6a141ca8485d7018e17e42df810507ea0fdc22c883b007208e426d83488073108c34194a50556021c6dc8038820b1cd42fc80c714ae108c991845d211e4b6425481a7026255ec24e829682074b64bd48e7881ff4f7c0a240cf8086033a06cc0430b2e033e0118301019d02c63938918815f07ec0c5403b8076530203bc27f04f202c2024c1e30739010e021804905bd01c607e80fb1e9101962eb85072af609f42df4051860e0bb417c8c34809301240748dad1c020b0cb3f955100860bb418383a519820744647404980860124060832100460bd429340498086012200ac0150621012601182e706021dea021c043071d011e181830705f23162021c047089a597410f95510bf6010ca3d905928f601fc99184f50091012e15394891281012613c8423018a55f40d482a7077628dcaf4404389ea3a644e28597043e03a405a800714d2036440a844d0bf603ec07e83d5008e4c8c4b086b31e9a247c1838a6b18e20834021404783f603a417580fb01ea01240da844d102a29a474c80d90bf6087c0ed8977008e0c1c6a482f90bda316413c81df084e086c9df803b015e0aac1e3868d0ba6578441893752ada1ae49a2859701460462023c30701d20bac0248e9912ee06d4aa8821f14d2036440a80fb074a0f4c53580470b26083407f404983f60c1c0c5404786060c1c6a8403d808e00f47c1823122be067c0324047807a3e0c118915f008e01240259107228e45740389159287645843a1805080e300f47c18049228e012c8ae8673008e441c118915f0e9a1d1c8b393b522d1019603b823122be01c48b4873f22ce01948b0803d1f06129415f915c80ef01948b08371007a3e0c0c482a280e301c40329161095e457401e8f8306ce456a038c065094a4582032c03d0462457c33b874f0e8645648b4839b0462457c3a191690e92459c33b8065007a3e0c8ae84bd03120a8c1684051893e45a2022c1e9152100f6118915f097245841c0823122be01fc01e84f509f6039c02290ab02120142022c07f007a13d407382310332457a01ec07f094e08c48af804500e2016c27b8103020a039c01180190322066488390ab021a00f49c48077071651244758212808b01fc02284fc80a306448834045899e12e48b084a722ba195c1978817279e0114198849900a2014c8838387228d0cc6118915f0a8a151c1989168808b129c8ae823122be01142a085470ef2441a022c0131d2e12e48b084a722ba195c258915b0462457c48c8499008a14fc85596b30f550cbe25c91610962456c31b823122be12049b585130a3242ac8b3835313850196118915f0af6)) (q (ReplayFast.packedGroup 6 0x599c56e872908761dfa008c41f1c9e227c9ba92cd0ba6130497186bb0be624b4993827720ca55b441784eb012a152c02687ba801b017454785f701262c040618adb2a2622c496992f52a5e1bec57c803315960044574805d151e004c0f080e707a204e42c9800d0a75030e0198acb00224b1c574409380662b2c0088ae900261e1c04985c115b5024e0198acb00222ba4009878710ca2be402e8a8f0e5237d445993612d0a11ac06383de8023114402e801080670174547803303ca2ba2019c03301ce01740f08a8e806701745478013006611ac7548b012c762b6c18783ab15ee08940054033802600cc57c805d151e031c58096ef01de2b6a019c01300662b6cb1d8b0108320f3ca9888a5108e227c96684430a260c9402e8a8f073e11ac2c6816b033606fc6fa80310e46124a019c05d151e00ccad78b008067004c063803308d501760908adb2cce11ac02e8acb0186039c009809315d25f640a48dad023a2c02090c05d1596030c07383a9061e024c5748121002636b4a868b0080bb024c5748013258e2b6c21080c301ce36b458085d5083e3844bec805d029202ec2fd81c308760b9457c85d7029e11ac28385850d062bdc005844f11f601a425f876f0b7e019ca0b414f8bae15040fe817f0df6142c0998e690a720dfc29e40c38026024c5748dad1602175420f95511c022b6c23580c315960f44006823b03fa2be437d85931c99030e009955115b6024c574843b1c0211ac6d696fb1601024e00981f701ce554456d809308d63a640614093802607dc073955115b60ec420880932d71030e0b88ab880af02945518013029e29b402b846b03ca2a14aa88e9901862a820b8c1ff0015053e05282948187002c0ff8a9c814b015c23580c31562029421296350025030e02b846b01862aa40a78a8502e22a8422085f70b9a060444f92cd0f021c8c0db88c503c205ac53641b780262aa40a78a8502e22a8422085f70b9a060444f92cd0f021c8c05281e114da16340b583cf047a28ca0c0d355258e2a7a0b8c87b2b59053e00996671c025f64550818114d9030e009805708d6030c54296671da62a8405d843b001613d45529547154d030e00980c315421ebc077c58502d60f3c95d84a7037d030e2fb951311624b4c052931503c22a7c9918a6c814b004c2fc83f907f610bc222844708862a745428aa10bee1ca406187870f022ac445892d32a5e2aa42eb85850a0e16fc25f80a5154d030e2238a850bee111454e80130bf2542455480c30ae2258427a8ab1154a107cad4800a8187111c5428445153a002c97388b125a6030ca978ab08187111c5428445153a4b9c45987a508862a84009826d018e1bec1958a6c80af030c5518201153e015c55485010aea053c2e080ef154211142238a9d150a5a149b088b32bf2002a0a7c0130f0e2ac40e283dd0882286c0db8a8481df080454f85c12c662a840a78a6c80af030c5518201153e03bc54295bb11624b4c3d7801307a2164c09c81bd0382074c02b8ab125ea1bec234810281df1c9c00580c31546004c2238dad01de1ba427a803481df29b41008a9f258e05c455040c381862ac42288013127e2aa40f28a8503ee261453640c3818603bc55040c384162a7c2148759002610c41d8872b03ca2a140e185fb2b9a22cc4019361052e07dc2268a6d043e076c0a4837506da0c3455484091bde164c24a80c2852f114420882fd2d71082e1008aa3002603bc55081e5150a17ec00581ff04162a740a48e1c8403004c14b820114da105c1518ab10baa3aa40fe8a852aa22a82151c20114da004cb1d8dad15420c245424201878615ec14b801305462ac46d6820115090a8e14b83c306810a5e00986fb0e0a09b455840ef81de07dc53640ef80265544077428995ba032455a40a196020284558426b84d600f47ef8f0d04ca5bd4810426b84d6094412e90051fba5bd4807418f85e6039a0c5c5d101421b7a087c1e10eed042622084350d490066084802300320a22084c0230032004c0fa9667020a0f3c225865081170794358403989a245d201ac0690d663f42006c421002600e40068591006a0c6c0878358806b165c21093e506b20d7c1fa831d0c9a11843c38718801b00e400680350a6600fc2478643258e062a01ac35f006a0b32006c039258e10840c7810f0a6604e4bd695ab06b60ffc200801301ce14ac2eb800b0962181c25085bf052e04242b2884f001a022c66c9388821304240be881502fd0a5e00992bb0e6a0af40d5418f89620b3201cce0f298e004c1bf85d700ce10840c785f90a0e25841b584b1059a043c6e780390a61063e707947b00260dfca6392c700160394261818f021212c43ed418f831e4b84073427d80da0c5a139c333063d08e611c91f5033e3e9211cc19d03423e9a089c113004508c643780228437086c0054221a1161d04844421b80221a6454d81e506dd033603481e30199085e0f085d084271c14425420d9f4e3efc36b8fc08013002491b42078d760fc20f9d261232e09847e741e98bf2209448b8a1e80db01b42df41dfad9e60020e8d40105e1065e80d90210e9e407a0bdc5a70b5250142b2405b80b6004a0b9c18502e605bc6e541738ebe1ac40c28113067a1e24210951d0d161dda038c17b02e6016c038417b832e008c300870b0c8e105c187870907560ce43fa92cd10ea) (q (ReplayFast.packedGroup 6 0x3c0f080190ba2008c00c800700b61324358857309d9005600a800f0032043a00ac007002613dc00a404f83c2003a012c00f0032001c02d80a6802b003c00c800700b6029c0118015001e006406f81e10315005604e800f80460064003805b001e17f43d1801b002a191c98a889f259a4b8c2784015802a001c02d8866802b003c011844508861dd43458600801f001c02d801b2ace006400d80070026030402d8015005a111400785e50ba24e4c2f3865d083e0e0c3828439061e0eac44f95a1100a56c43e787ff023609c42d88d9b0dfa4e442c4804f02925934b4e400f801e001c02d861b0046136414880cf0c95003e00d80c1001e58a4011401580360094003805b002a0304007802305de01c42f3865d045a19ec10991ab244a0a6411f4071800e016c00a80c100460bbc007867b017e58a430d40258412006e0038071004600640678077002202da007c00700b61e240458667290e52f400d89690116199ca43800700b6003c91883270f71003e0458667001e006ca5e93a9290e009401182ef012210dc210951d10810246003805b00260f5c0168014804b001cad5845f01ae0c9c055401b8226003e0458667004600640038013003652f4007802d0cfa521c0128a7d2532024403b80b7125a01c2012c00700261fcc02d823103aa48c2007c0e10036022c3338025298a0f3c1208f09001e000c0ae4025800e004c3f9808b297a038400d81850cce369c784867d03e24484321822f1f66484c9048261004a48041c4923c8037001c009801b0182022c48586672dea202c121408b8972022a070c0070729036e22192cb293902fe1858022813b006410b403d817e00f404e8efa817f080c133824e8117001c009808b01c213dc01182ef000e016c05f80db0f123f4a06dc0bf00460064003805b0f72036c08080770d321f4a080c2790846031449e82ab043a4f4a06dc00700b6036a070c08b0046001c009805b04ce097412880cf017e038436b87b9020e0cdc8a882ad0fe64f4c0808ebf2849041e003805b0c8a4f4c3c491e881c302fc003801323c646f48a787f329aa42f40ca80e701820f44a7340cf800e13dc009408b800e004c27b80070026022c19b87f3007a008c00c805b017e12d47c380cf1f561ee40a580e703c2132434c86de819f001c02d824b033e46b407380c10f7102fe003805b015b2914a43409d849209847c9408b896a001c02d86450cfa004c27b8a4527a6022c073809d29ce52ac3dc811924620f443f9408b804608e404594d5041a06647b6409d8c8a19f4003805b002613dc522802301821fcc03b809d0d3248c204ec0c100e1022e11c819f032a5354864404f800e265c009401da62a4cb4091401b80e20074209801b0032013c04581e5137e13b2045c01d060a008a027c01d0032022a00ec0710032001c009871d003a1a9420f85d5009e1bac0aa87cb0a4e008c35d857300220b5449b809d0cd202ec3468279015a041c1a480e0809f01c42ea841f003a1c7408995152a2e22c431292d32a621d9438086fb0b12141c09c889b009d02ae003805b0d661ee4933409d80321862038c00700b6006426480710025013e003805b0026013c0b7807183ca0dda027c0190c42006c00c80232ad6227c966828503ca4b8c00e401b82120066003828f0025001e0fa80070032078c3d1401983ea001c0278325003201c407385dd082e18042788e97004610ec43a88b100361e7c3c4830f01ce1aac0bb401b83ea001c27880190c02008c43a88b5110e013c187843b02b2105c45883e925a61fdc35d80e725fe1ec42fe868d050e109448886fb2be9001e0ac820902b23a5c3f880cf013a194413784250eb20304027832501d2078c00d81c31c021cd40eb8fb109fa03dc07885e1205241ccaf7942709c200f40038911017e5334ba084cb081102760ac802301d2111c22280e301560394229906e809f08140fa80e9024202740278696813b04ec090809d0ebe03a44348dca8277048406081e30276027401181ad2cfe174209dc3d12cfe5af43bb4121813a08140fa8e97004603a431286470182197441092ff0032380444f872d293e246204ec121051a0274102828d0cfe07d4b3f85fc824308140fa8e97004603a431286470c36208422380191c021cb40eb89191bd622cc3d2813b024218b42ba82e282770e8c32841218bbe08143128e9700321cb407481f50c8e380448c8deb116a221c45987a503ae10941b18022823b37040d08db480c3069403040f58af62462028c27301ea0142077cd511a861c0427a8d39098203bc57695511a0e11bc21d953b141e02ec5348c9481df13ec38040c38a1e287a004c009018603543c5858f02d60ef4094939d069503561e7878a81871e24004c0c309f65e140f880e50011030e06a858f02d6030c2528a1f0b5255c2061c0d50b1e05ac00b813d037e0e243e04039807211dc21e4095815e002a023c04700ae0bec0054093a7c20d343818a3080bb002c019c00d0022107c727889f0ffe4b3434c85d3002600cc261844500ba2a44add8df52b5a0784235872315ba039c2fc83cf047a16340b5819b037e00c49d6405d80265f640a4805d08d637ac56e92c702c62b3408e80e680bb004cbec81491c02599c10880e715ba1ca421d82e51c1a162c5818acd0a0e04ec2459482806724dc4318a9108d6) (ReplayFast.packedGroup 6 0x1f6cb9a419ba22a151c8e540cb808a1aec04a408389720384060807b02de0024700807f0016038c07284c30cf6496c84683b505122a2a02ac4b100c212e407080c102de004c03f807300f651ec3598083001601a40cd92c70cf6015492c928b0e8e00d202ac05514ae5384065419b8d6e4f84774408389620184041804b00f2005c4fa84b900fe03049d8938d0405020e03f807903e21244060816b0336001cb5e8144802f12c4030807f013e01e403981f1092203040708017000e06540de808b07aa16dc2dc827f03661ecc4c980828367030403f81bd0962018403c81b3018207c424884451c0201ec0ff92d0840709fc9a4964284031d3494641ff94860652022c049008907f60f18df083f3264400541f785061acc05a828a83bf086c05781df079506ce22481b31c9205120f8c4b1018215040c284a7097207c40d281f724e649fc875851b0056160c42a936d090e18f431c9181250a262c0e4903e83ef06142a080c100fe12c40d281f70e9e07e412b91c683f303040d281850a8201fc25881f70e9e4e3436741f7a47e4914923832d21a907c606084b9094e01fc0de81f9299207c492281f7248d07c60f8820124fd07e606084b9094e01fc99984b103f2080c253807f03fe07f2101c0c1094e001c1ea81950b72005c2b5807f037a004c25c809f00c220049ce827f071a080c32987710d66263c3c5420386aa52420fec4a700fe12e4923825b241907e606084a7000e0f540ca850d0b7215ac25884b9013e018403f81f903fa49fc9238249239220049ce839104fe5194100c74d250d07f6253807f03fa07fe131824d236d07f606084a7000e0f540ca850d0b7215ac258809f00c201fc400939d072209fca3281f103ee49120f8c74f03e107e606084a7097201fc999406181c203042838061032107de3a4924883e31d2c94041e98856058a0efc69903f6083a0dac1b5044241da032c065038e4c6a0ebc5070321013e28380e1009e075648b967a83a7073438481e6838b158c1a1415d82ba294c0a740c391e20b72003c0c3000d06de0f48006835b4dc400340bd817a001a00bc017000d045e08b8006834307e40034199a576001a0caca1f000d0646a4180068207040c003418f862a001a0c6c313000d062e15b8006830336b400340c7818e001a0bfc849000d05deab8800682e7087c003417183fe001a0b7c961000d058e48a800682bb24ac00341599182001a0aaca69000d053e39b800682974b64003413dafb2001a09dc26d000d04b6be88006824758dc00341219c22001a08ecdfb000d044e7038006821f54240034109aaa2001a083d3a3000d0406a18800681c317e400340df8c0a001a06bc585000d03562c98006819f164400340c18b1a001a05fc58b000d02de2eb80068157165c00340a78bf6001a04ec787000d026e307800681231834003408b8c16001a03bc609000d01c6303800680cf176c00340658bb2001a02dd45d28ce0b6a027c0070bae2842016c65b000d009639a82c8803713ec0034015800e16cc2d5801b0c1e13ec00a80250972129401681bf00b605ac48c873b009d016e2d985b9285a159448c804f8cc2013c13082550da60b144bc86ee809f3b2c76485451db100b600385b30b72129425c875909f60354a16856512321c9c330863304ba0b02012c0070eb216cc2d5860f0f1613ec27a8025005a01ac25e804f01aa016c032867b0015019602580f101ee37fc01d8de280b70ecc356404f949a5ffc32a402d800e009427a802d009e12c40328f0700ca3b3c3ad85b307f61d6420085b90e9a1d1c7918f27111a016a032c3fb0eb21004bff97e3128e016e02d839702d606941b4813680b71d64b4a8a572cee04e4847404f949a37042418dc4805b01fc46d4025800e16cc2d5860f094e00940df849f2fc63c1c0968ece804b1d6406a88250135008eb74892e802b006c00a80070b6616acbfc860e802b001c2d985b90b56006c30780150962008c27a80e709f6019c3ac84012dca00b41b0967711e2009436481f51be100b61a985352ba1005600380230b7216cc2d5801b0c1e13d407384fb00ce10143ac804f005a00546e0811d03220d4c6d28dd100b6371425788bd291250ec3c585352c86235c6d882a9112d016e3a48dc0802b001c00d84f501ce00540cf818d033a3914765805b04ca3c1a02dc06728763e1a027c19503323702011c007004613d41f240259e1606647134023800e16cc20385b90b56006c30784fb09ea019c20287590f16009425384b10046013c11a81412de61a0c29a810d01860ac409b891900d218d4785404f8eb22494b3b93e11c59009607385ab0b720094492802d0a721b9a016ce1f033e3682012c0e700ce101420385b30b561d642dc823502821a0c1588df11e16067c6e44023823659dc373401d857a00d200dc01b000e18342cb84b70b2213d407381411bb20654719401b800e18342cb858b096e164425a84fb09ea039c00d85c10e6a00746ea81f5057900763ac82c30e4e06540c68e2f03be394a00dc0e70b660fec6ec818f033a06540ed94b11db638ccc0083531d360e2c79f4019894a512200ac19f0589004e27a8006801f001c2fc858500c9001e00d8007001e004c02d973e801f0094027800f00320074353400f8036003c0118019258e07840b94013802a001c009801b005a)))) (q (q (ReplayFast.packedGroup 6 0x4c257800300360f44091846303220fbc211812d05b202d4a7380a1009638640e98f0c802f198c00181470cf900260548904800f00240f94003800e031c0608003016e009c28384a5095e008c01686ed029d000e00d80070972005c1e883cf0076000c70989f70026031c700804f1c3202ec01093ff27c2074c135804b1e8d00ee333943b04865b4405e4003800e005c1e883cf0972031c0608e01000600eca7387ef009e50ec3d9404f93ee0064a4482da8077000c0028007002e0f444fb84b9018e030470080c5161a0374a44803b27c2130c8f2923304a23f5201dc00707a227dc25c80c71c02062417b401992e2386404980d2802f001c25c8013018e030470081c1032202b400b8663003200dc0b694a50199006600380170cce12e400c94ab0079006600380c1097207040df815f28f600640a24017800e19f432280c1097206fc0b5877d0079002632c84c2800f00ec0638007001205ac00b4007807601fc060800701a20152003c03b00fe031c03681f10922030402781bd000e00c40588144809f031c01d806d00fe1194b4a808b1b9e030403d80151c0203840b4815f0abe16fc02a83d5272e021c027406d83e2124406080e1016e009c28382a503320694490405580aa020a027d02f01da40b201dc03b0036002c02783d100da01041e780c7018219ec03a8507036e123203ac6b727c24644912825d1f9100ee063804f07a201b41e7804b00ea00ec7d786b7070a12840ac403b818e013c1e8806d079e012c03a8013157e03a400a80f7094202e435b82f70076409a05cc0e1016e141c087818b08b6116413e40758df6004c55f804f079e0f4403680c71c0201d422d84590312005406080e1029604c429881a72a7215a203ac10f031101b605c8075009e031c06084bd079e0f440ae806c8173030400d8075009e0f3c05c80bd018e12f41e8815d2aae380407f82f68173013c06084bd079e0f4403a815d0036031c70081ce80eb013c1e780c1097a0f440638541034e158c0eb806d00961adc0c280b901aa19ec03a40d5a19e0acc196920681734894913873f242901b635b801b097a209400593e10cf61214912404f802602e4060806d004e07040c784bd298e5eb402795aa8173030403681bf0ac615740b581c101c20d0c1ab81d480db01b406081bf0382031c35b810d028a00fc0e284bc80db004c05c404f818207040df8169025e10840b5801500da004c027406d838e038425e855d0ac6022c1a1834700d902e606081bf02d205ac0e0804f097a158c1a180c702720a641218f96809f03040df816b038214cc01f8343017204e402740b9807e295c24740b1ad7a006600d967f011e0f4400d967f01c64b1c0728019009648648fd906f01e21d3c7d684b92445006600d80b10e460062058c3d10036002c991842f07ea59fc0718465013a4b1c0728421004e02c4b4a969106b6046c10a80b920f6424c3a690868173119404e80d30efe22c41d685d5039602e405240b1a6460fd41e88465013a03942108027253a49ac3a7874d255a4af4bcf97350cf9023e05484c2803303541e88465016203ac25c83d108ca022c07080eb08424c8c1fa979f07f60fdcb3f80e3013a373c9638027038206fc09a89f50032023c2df850d00261c641ad81b5131607e40698df90e521a64689800d0e060bda075c0eb01ca0f4492d8747251903ae07283d101aa1d143a1925081ab130c0238e010151011e39387b4804f0c9428980d50272004c10d804708420f4437187db06d204640d08073013e129c2588eb9097201c409981d7042203ac141947b2f9a268c94b87350d52048422393ff08120d14393810310f2095c86e90352486009c0ee4103a1ee413c93b9193004f009c0ed40eb87a21084269967f0d51011e00d813901aa011c3ed81a10f161c5c75c4047843225dc39382170e6a04e400980eb016a011c2ce40eb8272004c06a821b043225dc393821d042e1cd438880eb023a1e2cb6387170d9a14ec24584a1095e05cc07296030ce903ae0c181032e8e1c5c1a880ea843b05846dc8045012a032c33d8863267222d40238305110e0bac81986dc843706bc03f81bc843302dc0bb88cf0f15085e09c80d50f2a0f343c581a10fb506ce04e80130365084e0fa8e70842325dc0b782c2803b027400e40d180964ec2050c2bd01a1025e050809701420264631401587e600520eed16f22ee15148b641db8c7a1f6410c4057855a09ec02b40ff8fde03fa0d9c05d1615066e0ec81db089a40aa099c0b7026607720c8d6f927520f440d9418d80ba2c4a0bdc0e1031a026ca16844302f61182068c4c327c24af2028d57d0846118c1fb821114a21edc31f844308ca0f5c420801b004212d4a169487095e129430f8a45031a05bc09d85af0e3e064406881a700a2130c15e846b253a467c0cd824724690146025805113990846211846308861194abe801b00420f4407384b5291250b425c84a5031a05f416384c300a21ed2010c2110426108c00d8445004209e4b658217115e5c1210bc279088a5af44578cb88427108c108801b04f21fbc15482b91c25084600d80e2841f02ac0de420d841e083495b86d92461083e955820d841a1b5442c420da55e1b5c914420b87f24c8c40c420983ea00320a8c3eb02a10816aca870f139e3e3a101c2f31cc907fe15a82bc8367) (q (ReplayFast.packedGroup 6 0xcec8f9936b0a82195c3a493b1102e47f49c693cf28fa469c8fd8053092e13a4835802f052500160d28001802612e400180090036025433d8017094e0004094831912ed0006004801b00060f2c00b80450982129c2588723000201840ca822b09fe172c0018045012a17cca9093268003005c03f81bd0006002400d80950cf612e425384b10002022c038801500f2027c03989772602007400f80072c22009c00286f30e61001600186130ce2089c01c83db0196001200fc0450b7e14d49cb822b205e15d493f84e925190076a64943d0ce20a7a00bc0910001002600d8013014e387408480ab00fe129c00485410039002605380ab2786042470e8e87000612e403f81070c4625dc09487230012005c18282ea802f02ac0cb801f0132130c3d680172431007e055842d10e61eb400bc74f2445002600180ab00160f1c02f8099032d00060008009014e3872004c01b0006004c02283cb012a0024aee8305086a576cb6a868d03be22e40d6806710264dbc23a842b03f62a7a004c01b0012004c2538003008a0f2c04a80ab12ee005c0a98a8d020200440338378802f0c1c06c921e8003006c00f800901ca000c000800312ee1c9c04a8045019619ec99c801724d9007e05381010212000c000800912ee01dc253801d8e6a000c0d88273002f11541754009818207c40bb849114cd000e0558002800f044408a820e800b1d2c10040038006001403d807f08ca027448c80070016005ca4e92c70846002405240178006001403d800700fe119415e8735002e002c04e84c301ca4a74935801d01c642540d980d3264e1d34a99401d800a000c39a807b000e0af400b84c301ca029c09e84471e32069482981c921f9005e002807b000e01fca3d80a52d7a000c2328919013a01ec0058009a5720bec0448acd15ae1a6c33d8206800f004c0038003000a01ec03f846512325d1c05a862308460484a4e873500961aa413984ab2761001e0028079000e001403d807f0012009c25c8017003a02640f383c70782534200ec42302a2117200bc009004e000c002807b00fe119404e902d026e52dca7993b1055a010c18382f904d207f45dd4009800a000c03f8009003a007c39a804b002d007e002807f08ca027496386b7205a512ca5d80da803b000c002807b00fe119448c809d003a108ca52949d015a030a00ec097039a107c1148a1b023605241074009800a000c03d807f08ca24640a380090096005c00e815708e100762118ec7147d005e814901f0e8e406a004c00500fe119404e949d258e108c35b92b90d6612e432940078962001600280090006001c00e801f0082006c00b804b2b29005e39a82bd0409002600380030e6a007c004816f003a001400a8017038604f4090844702c2056c2a98ea5145205cc1698299007e10240e0845b03d5005e00b801f87a202c200bc00900060014a33801b0422001c0098735003a010400b808b003e0084139831904be391a010c0630489007e004816f000e007400181c10376068c03193af0306184c14c81151299005e002800902de05fc35b81ea8013001c00280030e6a00241e8801f00e2005c0dd81eb00424ebcb018299088a048a010c005003e01c400483d11431007e250801c801301c42324007879e1194038801d079e0704963803f037e04340a2852b016e059c00f949d084638141f98dcf00362764084844300ca14c434180b5272e06e4072800900d2001a00ec005097a000ca33801d079e0d2c24f80da803b001425e800328ce008400d8735004611140d4827926460a0400993ed003a016c025861304465652011c0030e6a001425e946700360394011802d0096130c7eb825123cd00b639a84bd28ce489c8d982591f61008e07283d9057a011c18393568043000c002801b097a11941e78825002623840108445088e0394071808f257e0f6415e8daf060e2662010c00308ca0f3c470812308c60fbc21181a9016a1acc072820d00160f641e3804b013240a200bc005031e07aa002c003000a006c2d485af013605bc161801707a20f3c4708191094a004c25782cb0046144429d81a729aa00841398e47003a0af4123825d018a21047d040238c2e5b0200bc013037e000c00281c10652006c2d7816f0586005c211947b293a117439a844700421dcc00581b50066034a00bc017038200f43228ec0802f00142d7816f0036000c05a81c1058652f400b80230042042435980cd11d1001600b8005088604241e789d9003606fc0b3949d08ca373c06d83f3084652f400980b5011601c42df802300124e5c0dc807c8013038c072800880471acc05a80a5006a015c3a381f68043012c39380199f6203dc078902920e600dc9ff40058026005c010808b002e008400c867d0c3a00b4991861f29760274038801b002a008c10585bf145e133409080051c26013a016c00307f20fec22c8447038206fc0868183011601c400997de8033005c010809d0322184c30a86430c8a006c00a808b00e2004c29a801908b25eb401d40198a6a4c8c016820b0b7e28bc266808d02420b5c00c402d8efa028c12196d104350086232801b07a212bc01686410c8a04b401d846300420fbc1538840807704ec22284471082038c027402d88ca004c257801b07a219f4a5d8021088a111c02880e31192539c0898191025a0062010c4652912) (ReplayFast.packedGroup 6 0x1e5c2828486803f006c00b801d12ee0144005933b10ea10bc00f966515b1004600d805115d6004c006800b004a00441b740258036014400e8977002600b407380250e522b64b3381d0804b005c00d8067003a25dc05f809b00a2004c01680e7004a04fc214800d15da172c57585f300161aec2609327116222cc45a8833100e1e943d384ff005612442b2804102c61bec1e487528083006c009800d0b96002c35d868d11e238a4ad285172535009600d801700a22bac00e897700260034005850701ae174c008836f2d8e1c5c346814f08f61284ad285651ca220c200ec0170036004c01680e700a2003400585410bde1c9c2bd803506de019c2e9804115d61304993803b116202ec4198807003a13fc28081e106d62bb4546804b019e055401240418036005c0098051005a039c39385ef1592231c0f08ad9151a112c96d80bb15d600ee00d8013001a002c35d883c806b006c0288013001a0164005402d80360144009800d0016016c00d802d00a202ac3938013001a174c2f7800b15d6130435d9327116222cc45b8833100e1e9401d84ff0a022bb40208ac900ae018423d803480af006c00586fb12fd00b600d801712ee017c0288aeb0be6002c35d8013001a130400a80ab267622c445a88330f4e221c015849100ae05ac2e98011005a201c1b783f909fe019c2b285bf109e021c00e80630d1a0d22031c01b00161aec33d86dc803b006c009800d00a2174c0058aa3003a0a6a016c0170036015c0b5805100be002c009800d15d6551c05d965f0be61aec99d88b50f4e00ac248802d116220cc26080150156174c008880706de13fc033856501364d24032806100c611ec0a78aec80cb005c9a4806700261db4a29867105c21a04201827c80c7006c00586bb0156018428b85152535018600d805100260034005801106de174c26095a509ae1a340f4801c80af006c028805f0016004c0068aeb267602ac2e9805680bf10bcb2e801e80af006c00b85f300161aec009800d0982015a02dc36f00b300445754057916222d440387a709fe0a7401540558afe2c4a029c00307410146028801b0016014c208843500aa0ec40b8805708d60c14b5c40578036004c0068e992cbe130c55d80bb2a91015600d843500a6042400584510026003402a89772cbe2e0c56e4055803610d4029810900260034ac78055004e2b7c4ef81ee80ab006c0298109001622e4409843508ea2b1a029c01b00160c1400d8451003e07941e284110016115c40792cd13f10146009837c809f006c54d81e11505012e3ac80b2800b006c15e8004807720dc01d4047800208ca022c00301dd01060558372807f00040dd403d8156070201cc0d7033100de0558036806b02dc29a401f8882006c21a8a8c803b006c0858c2b0019005e00d8035002e002c00e8003014e007c01c401781c200740fa80168073038400e80170e4e15ec06f8116806b006c070801d126a005a00ec01b003a029c01a80e1015625dc2f1804501961c9c43188b5116e1e9c01c81170076004c5f8403b8ba613040158543105900e600d801d014e03844bb80cb10c622d43d388b70e4e011405585e303f6004c00685d30056045c00d8543002620b4260800c806f00040df403583c6006c0f28152803b006c00e403380360f2c10480e700360424681843b078e003413a8d368063006c0c08142805f06040fd8d05003617cc35d81811a06029c5078c8703ea38740aa80e701760594ab681ff10850016002801b002e00bc0fa814c805f006c49a40058036000c0be8735223e005c0098031227a00bc00586db0db200147e89141013a4bf2017c01b000605f439a8017223e004c0178f7d096e44e407a8004805f006c0174031897212d40d5402f81e603e482d8967200100b600d8a8d003603240f6402b898213aa011c0a70335005e0018104800b004c00290a7002e3dfc011913f005644ec258912f0e9e44b403f80e726d6205c9e784a72266195c2bd8743093245140299475222d001600b8f7f000a00c4011913f0036016488b82532241005e015806b035e008c89f806b002e00ac25e913b0a661d248a1402b8156039c25b8f7f033a44b40c380cf004644fc0a0834f04ca4442011c4b922423dfc12e8251222252f488b401780363dfc00984a3005644ec8a2866f005e169c05b81af004600b400181bf200603dc019854128ba076400b403388d6127412c9441222d00be251802f01c2026a017c02b228a19bc251913b0e9250f48a1402d8036004c251802b227645143a491430e9e36e4ba3912d26fe0d4c08794ca8057129489f84a30e8644ea011c013094e039c0cf8f7e80430174573401f803e1aec109401f8d76064a00ec0a70405005e2ba822a801303dc8104007800e02ac25c807f10e602ac25c800100fe4e349d84007800a12c425c8007094e061400b80090e9e480c865851b0b06007442a40178e9e4832004c01b0a8202ac00284b10972000403f80130006151400492032196489c28d802b271a46ac029865f002e00743ee82a10e6a48941b2810928fa08dc04a86bf24450076015936d090e18f431c91612442262c0e49020802f1514913801b0a82000c02284970212208c9b684870c6218ec31c922524425ad42b0922880131d3c003c00100fe02ac25c80050962004c253801b030a47d48f891f7218a))) (q (ReplayFast.packedGroup 5 0x5c0068011001e0512003c011000e004c01a400f801a001c00a80090006007c008800e802f002400d8021007d00460048023002d0006004800100350036003804b0006006c74c80168013000c00d8165002d001e001801b2cbe005a002c02500121d24813802b1f5d000e010801b004a00a40098003002e00ec39a802f0f16015c002800700323ec401f803d003a00ac0a483a320e640a40188035005a0104191830d024d0016014801700260094010801b000600ec39a8057001a00bc3c58011006600146f5843b1166200c01b8575008a009c00c8fb1007e00f400e81490746551c1ba830f19a100de01280290042000c39a8057243900be00180290e6a00ec3938025247900a600d8109002d009600d8043002d0086055801a803f070c00bc0110006009400d801300a2012401c804d003e1c9c01d87290e462f8c02a8bc302d611e400b803717a602141d1804f07c61f1a00dc0290035007e0088003004a014a001c0290006006e00980e680130024010801f1e95001601780048033001400d80188047006c0114057803607fa02ac11f0009014e00d812a80a305d4002404380860012024c0490009013e13a8004809b02bc002404b80365d7a020c01b205500ee00d89768073283c0024017802e50ca01ac01b27fd00b600d80b4805703dc002402983ea0012012c1e30009008607e8004803f03ec002401d81e20012008c1fb000900360028043000d002e0028fa701ee407a004c00500123ea2002c011000a0274001801d009e006c0088005013a007458585f30026003400581210176382401d8ae70e4e0aea00ec01b0022004c02e4005802e006c00980110006039c005800502de0074963801f004215fca16806e8043005c00d8011000a05bc0bf80130319007e00b801b003e004c008800502de000c00e92c700421ca40738421254a07ac2bd84a502f611aa00fc0170036004c008800502de000c0bf801d258e008439480e7001a002c4d996951fa24a9434c8054800b005c0bf8011000a110c0918017002205fc00292c7003b005c00d817f00a60042002c01b017e11ac00980110006039c0028181004215dc0c640118036004c00685d3002e006c009800d0016014457586bb0be6007c45a87a72ada00ac026849111661e9440188b1108a00b40738011003a25dc01a836f0eb2019c56488d5004a1a7434a868f154610ac0148aed0a0e062c0ac80390e46052417f827d085e0e4c7068ad8805304940bc85031ace19e441440258036004c006800b00a22bac35d85f3003e22d43d3956d0056013444388b11066007426088d52b4a578436e8029010218dc6b3882326da) (q (ReplayFast.packedGroup 1 0x62528000800b0024000c00b001a000400380048017008400380250002002a004c0292859000e01080090ad6000a006c00d003600840048046801b) (ReplayFast.packedGroup 0 0x80050005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37134 : (runProg 6 (evenMask 217) (s37134,get4 s37134 0) p37134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37134 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z6930,(R u1 Z18 1)⟩,⟨(R u16 Z795 16),(R Z4523 u103 103),(R (R Z7642 u64 64) u88 88),(R u16 Z795 16)⟩,⟨(R u93 Z1495 93),Z5278,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6126,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3823,Z7138,(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z4747 u120 120),Z7779,(R u93 Z1083 93)⟩,⟨(R Z1733 u36 36),Z5515,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2708 113),Z6406,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4042,Z7290,(R u104 Z383 104)⟩,⟨Z1217,Z4874,Z1217,Z1217⟩,⟨(R u45 Z2084 45),(R Z5648 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2956,Z6596,Z2956,Z2956⟩⟩,⟨⟨Z563,Z4316,Z7533,Z563⟩,⟨Z1390,Z5010,Z1390,Z1390⟩,⟨(R u60 Z2261 60),(R (R Z5828 u103 103) u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6793,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z6976 u88 88),Z35⟩,⟨(R Z930 u84 84),Z4600,(R Z7673 u88 88),(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),Z5301,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6210,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3874,Z7178,(R u14 Z267 14)⟩,⟨Z1128,Z4801,Z7830,Z1128⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5552,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2754,(R Z6450 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z471 14),Z4088,(R (R Z7342 u64 64) u88 88),(R u14 Z471 14)⟩,⟨(R u93 Z1293 93),Z4922,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,(R (R Z5683 u103 103) u120 120),Z2157,Z2157⟩,⟨(R Z2998 u124 124),Z6662,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4362,Z7564,(R u16 Z584 16)⟩,⟨Z1412,Z5045,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z5964,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3327,Z6816,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,Z7016,(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R Z4643 u103 103),Z7693,(R Z985 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5438,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),Z6254,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z3982,Z7224,Z310⟩,⟨Z1160,Z4821,(R Z7852 u64 64),Z1160⟩,⟨(R u45 Z1873 45),(R Z5582 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2802 63),(R (R Z6490 u64 64) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z508 u78 78),Z4196,Z7393,(R Z508 u78 78)⟩,⟨Z1336,Z4960,Z1336,Z1336⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u60 Z3056 60),Z6713,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4414,Z7586,(R Z617 u80 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5223,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2329,Z6004,Z2329,Z2329⟩,⟨Z3434,Z6865,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7084,(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),(R Z4696 u120 120),Z7723,(R u20 Z1003 20)⟩,⟨(R Z1655 u80 80),Z5476,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),Z6360,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4018 u103 103),Z7248,(R Z349 u103 103)⟩,⟨Z1200,Z4843,Z1200,Z1200⟩,⟨(R u104 Z1966 104),Z5620,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6544,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z543,(R Z4223 u103 103),(R Z7506 u88 88),Z543⟩,⟨Z1358,Z4985,Z1358,Z1358⟩,⟨Z2232,(R Z5790 u103 103),Z2232,Z2232⟩,⟨(R (R Z3179 u61 61) u64 64),Z6742,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4482 u103 103),Z7625,(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1470 29),Z5245,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R Z6054 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3527,Z6890,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z6948,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4532,(R (R Z7651 u64 64) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u104 Z2472 104),Z6156,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7155,(R u65 Z232 65)⟩,⟨Z1105,Z4771,Z7785,Z1105⟩,⟨(R u100 Z1749 100),(R Z5524 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2726 113),Z6416,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4055,Z7309,(R u1 Z408 1)⟩,⟨Z1221,(R (R Z4879 u103 103) u120 120),Z1221,Z1221⟩,⟨(R u109 Z2115 109),Z5657,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),Z6634,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,Z4326,Z7547,Z567⟩,⟨Z1395,Z5024,Z1395,Z1395⟩,⟨Z2272,Z5841,Z2272,Z2272⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6800,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z6980 u88 88),(R u1 Z42 1)⟩,⟨Z934,(R Z4608 u120 120),(R (R Z7677 u64 64) u88 88),Z934⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6218,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z3878,Z7202,Z285⟩,⟨(R Z1142 u88 88),Z4806,Z7835,(R Z1142 u88 88)⟩,⟨(R u100 Z1852 100),(R Z5560 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2779,(R Z6460 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z477 14),Z4096,Z7349,(R u14 Z477 14)⟩,⟨Z1315,Z4928,Z1315,Z1315⟩,⟨Z2166,(R Z5689 u120 120),Z2166,Z2166⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6672 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z595,Z4378,(R Z7571 u88 88),Z595⟩,⟨Z1416,Z5208,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z5976,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z6823 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7021 u64 64),(R u1 Z91 1)⟩,⟨(R u20 Z991 20),Z4656,Z7702,(R u20 Z991 20)⟩,⟨(R u93 Z1590 93),Z5445,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3992,(R Z7231 u88 88),Z320⟩,⟨Z1170,Z4827,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6500,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z512,Z4202,Z7490,Z512⟩,⟨Z1344,Z4967,Z1344,Z1344⟩,⟨Z2199,(R (R Z5728 u103 103) u120 120),Z2199,Z2199⟩,⟨(R u60 Z3066 60),Z6724,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4442,Z7599,(R u16 (R u14 Z682 14) 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5229,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6012,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3455,Z6871,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7106 u64 64),Z139⟩,⟨(R u20 Z1007 20),(R Z4716 u120 120),Z7727,(R u20 Z1007 20)⟩,⟨Z1659,(R Z5483 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2612 113),Z6374,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4024,Z7255,Z353⟩,⟨Z1205,Z4850,Z1205,Z1205⟩,⟨Z1996,(R Z5627 u103 103),Z1996,Z1996⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4228,(R Z7510 u88 88),Z547⟩,⟨Z1368,Z4993,Z1368,Z1368⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨(R Z3183 u61 61),Z6746,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z782 16),Z4491,(R Z7629 u64 64),(R u16 Z782 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5252,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6074,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3533,Z6896,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z6956,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4538 u120 120),(R Z7658 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5288 u103 103) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3858,Z7161,Z247⟩,⟨Z1114,(R Z4776 u103 103),Z7821,Z1114⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨Z2738,Z6428,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z441 65),Z4066,(R Z7319 u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1260 29),(R Z4885 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R Z5672 u103 103),Z2133,Z2133⟩,⟨Z2982,Z6646,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z572 16),(R Z4338 u103 103),Z7554,(R u16 Z572 16)⟩,⟨Z1404,(R Z5030 u103 103),Z1404,Z1404⟩,⟨(R u100 Z2279 100),(R Z5853 u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6805 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z6987,(R u65 Z63 65)⟩,⟨(R u20 Z945 20),(R Z4627 u103 103),(R (R Z7681 u64 64) u88 88),(R u20 Z945 20)⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z6230 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3882,Z7209,(R Z294 u78 78)⟩,⟨Z1146,Z4811,Z7840,Z1146⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5566,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2783 u120 120),(R Z6472 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z489,Z4101,Z7364,Z489⟩,⟨Z1323,Z4932,Z1323,Z1323⟩,⟨Z2180,(R Z5698 u120 120),Z2180,Z2180⟩,⟨(R (R Z3046 u124 124) u127 127),Z6680,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4394,(R Z7575 u88 88),Z605⟩,⟨(R u60 Z1420 60),Z5213,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R Z5984 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R Z6827 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7028,(R u1 Z103 1)⟩,⟨(R u20 Z995 20),Z4675,Z7714,(R u20 Z995 20)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z4002,(R Z7236 u88 88),Z329⟩,⟨Z1174,Z4832,Z1174,Z1174⟩,⟨Z1934,(R Z5600 u103 103),Z1934,Z1934⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6514,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z524,Z4208,Z7497,Z524⟩,⟨Z1348,Z4973,Z1348,Z1348⟩,⟨Z2210,(R Z5734 u120 120),Z2210,Z2210⟩,⟨(R (R u60 Z3074 60) u64 64),Z6728,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z724,Z4450,Z7615,Z724⟩,⟨Z1451,Z5235,Z1451,Z1451⟩,⟨(R u45 Z2337 45),Z6020,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,Z6876,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3763,(R Z7115 u88 88),(R u100 Z174 100)⟩,⟨Z1042,Z4738,(R Z7732 u64 64),Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5490 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z6382,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4030,Z7276,(R u16 Z358 16)⟩,⟨Z1209,Z4854,Z1209,Z1209⟩,⟨(R Z2002 u40 40),Z5633,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2928 113),(R Z6568 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,Z4236,Z7516,Z554⟩,⟨Z1380,(R Z4998 u120 120),Z1380,Z1380⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z3199,Z6757,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z786 16),Z4496,(R Z7633 u88 88),(R u16 Z786 16)⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6086,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3543,Z6906,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z6964,(R u65 Z30 65)⟩,⟨Z908,Z4547,(R Z7669 u88 88),Z908⟩,⟨(R u29 Z1507 29),(R Z5294 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6194,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3864,Z7170,(R u14 Z262 14)⟩,⟨Z1119,(R Z4780 u120 120),(R Z7826 u64 64),Z1119⟩,⟨(R Z1789 u36 36),Z5537,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2748,Z6440,Z2748,Z2748⟩⟩,⟨⟨Z455,Z4075,(R Z7334 u88 88),Z455⟩,⟨(R u93 Z1281 93),Z4892,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z5676 u120 120),Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z6654,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4351,Z7558,(R u16 Z578 16)⟩,⟨Z1408,Z5036,Z1408,Z1408⟩,⟨(R Z2291 u124 124),Z5954,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3320,Z6812,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z6995,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4634 u103 103) u120 120),(R Z7685 u88 88),Z979⟩,⟨(R u29 Z1565 29),Z5432,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3886,Z7220,(R Z299 u78 78)⟩,⟨Z1153,Z4817,Z7846,Z1153⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5573 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2787,(R Z6482 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z501,(R Z4108 u120 120),Z7381,Z501⟩,⟨Z1330,Z4955,Z1330,Z1330⟩,⟨Z2185,Z5718,Z2185,Z2185⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6706 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4403,Z7581,(R Z612 u80 80)⟩,⟨(R u20 Z1424 20),Z5217,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7061,(R u65 Z117 65)⟩,⟨(R u20 Z999 20),Z4688,Z7718,(R u20 Z999 20)⟩,⟨Z1639,(R Z5460 u120 120),Z1639,Z1639⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z4007,Z7243,Z340⟩,⟨(R Z1196 u88 88),Z4838,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1948 u40 40),Z5606,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2847,Z6528,Z2847,Z2847⟩⟩,⟨⟨Z534,Z4212,(R Z7501 u88 88),Z534⟩,⟨Z1354,Z4980,Z1354,Z1354⟩,⟨Z2225,(R Z5743 u120 120),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6736 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4462,Z7619,(R Z772 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5240,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),(R Z6028 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,Z6881,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3774,Z7122,(R u100 Z182 100)⟩,⟨(R u93 Z1070 93),(R Z4743 u103 103),(R Z7758 u64 64),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5499 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2633 60),Z6396,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z365,(R Z4034 u120 120),Z7284,Z365⟩,⟨(R u20 Z1213 20),Z4869,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z2071 104),(R Z5639 u120 120),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2942,Z6582,Z2942,Z2942⟩⟩,⟨⟨Z559,(R Z4240 u120 120),(R Z7521 u64 64),Z559⟩,⟨Z1385,Z5005,Z1385,Z1385⟩,⟨(R u60 Z2248 60),(R (R Z5819 u103 103) u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3208,Z6772,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4518,(R Z7638 u88 88),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3566,Z6914,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z6931 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z797 16),(R Z4524 u103 103),(R Z7646 u88 88),(R u16 Z797 16)⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6130,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7143,(R u65 Z221 65)⟩,⟨Z1095,Z4749,Z7780,Z1095⟩,⟨(R Z1734 u36 36),Z5516,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2713 113),Z6408,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4043,(R Z7291 u64 64),(R u104 Z386 104)⟩,⟨(R u20 Z1218 20),(R Z4876 u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2089 45),Z5654,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2958 60),(R Z6600 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z564,Z4318,Z7535,Z564⟩,⟨Z1391,(R Z5021 u103 103),Z1391,Z1391⟩,⟨(R Z2264 u36 36),(R Z5830 u103 103),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6794 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z6977 u88 88),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),Z4603,(R Z7674 u88 88),(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5303 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6212,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3875,Z7181,Z270⟩,⟨Z1131,Z4802,(R Z7831 u64 64),Z1131⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5553,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2757,(R Z6452 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z472 14),(R Z4091 u103 103),Z7344,(R u14 Z472 14)⟩,⟨Z1304,Z4923,Z1304,Z1304⟩,⟨Z2158,(R Z5685 u103 103),Z2158,Z2158⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z589,Z4364,(R Z7565 u64 64),Z589⟩,⟨Z1413,(R Z5047 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5966,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R Z6817 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z7017,Z87⟩,⟨(R Z986 u84 84),Z4651,Z7695,(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5439 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6258,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3983,Z7225,Z314⟩,⟨Z1161,(R Z4822 u120 120),Z1161,Z1161⟩,⟨(R u45 Z1885 45),Z5587,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u63 Z2804 63),(R (R Z6492 u64 64) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z509,Z4198,(R Z7396 u64 64),Z509⟩,⟨Z1337,Z4961,Z1337,Z1337⟩,⟨Z2191,(R Z5725 u103 103),Z2191,Z2191⟩,⟨(R u60 Z3060 60),Z6717,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4422,(R Z7587 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1429 60),Z5224,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7093,(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),Z4702,Z7724,(R u20 Z1004 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5479,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6362,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4019 u103 103),Z7250,(R Z350 u103 103)⟩,⟨(R u20 Z1202 20),Z4844,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1975,(R Z5621 u120 120),Z1975,Z1975⟩,⟨(R (R Z2865 u40 40) u64 64),Z6546,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z544,(R Z4224 u103 103),(R Z7507 u88 88),Z544⟩,⟨Z1359,Z4986,Z1359,Z1359⟩,⟨Z2235,(R Z5791 u103 103),Z2235,Z2235⟩,⟨(R (R Z3180 u61 61) u64 64),Z6743,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4483 u103 103),(R Z7626 u64 64),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6056 u88 88),Z2382,Z2382⟩,⟨Z3528,Z6892,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6949,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4534,(R Z7653 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R Z5285 u103 103),Z1500,Z1500⟩,⟨(R u104 Z2475 104),Z6158,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7156,(R u65 Z233 65)⟩,⟨Z1107,Z4772,Z7818,Z1107⟩,⟨(R u100 Z1753 100),Z5526,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z4056,Z7311,(R u1 Z421 1)⟩,⟨Z1225,(R Z4881 u103 103),Z1225,Z1225⟩,⟨(R u109 Z2116 109),Z5658,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z6636,Z2965,Z2965⟩⟩,⟨⟨Z569,Z4333,Z7549,Z569⟩,⟨Z1396,(R Z5025 u120 120),Z1396,Z1396⟩,⟨(R u100 Z2273 100),(R Z5843 u120 120),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6801,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z6981 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z936,Z4615,(R Z7678 u88 88),Z936⟩,⟨(R u93 Z1535 93),Z5422,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6222,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3879,(R Z7203 u88 88),Z286⟩,⟨(R Z1143 u88 88),Z4807,(R Z7836 u64 64),(R Z1143 u88 88)⟩,⟨(R u100 Z1854 100),(R Z5561 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2780,(R Z6466 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z478 14),Z4098,Z7351,(R u14 Z478 14)⟩,⟨Z1316,(R Z4929 u103 103),Z1316,Z1316⟩,⟨Z2171,Z5693,Z2171,Z2171⟩,⟨(R u60 Z3009 60),Z6674,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,Z4379,(R Z7572 u88 88),Z599⟩,⟨(R u60 Z1417 60),Z5209,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R Z6824 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7022,(R u1 Z92 1)⟩,⟨(R u20 Z992 20),(R Z4660 u120 120),Z7703,(R u20 Z992 20)⟩,⟨(R u93 Z1591 93),(R Z5446 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z321,Z3994,(R Z7232 u88 88),Z321⟩,⟨Z1171,Z4829,Z1171,Z1171⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6508,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4203,Z7494,Z518⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨Z2203,(R Z5730 u103 103),Z2203,Z2203⟩,⟨(R u60 Z3067 60),Z6725,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4444,Z7603,(R u16 (R u14 Z684 14) 16)⟩,⟨Z1440,Z5230,Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,Z6872,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7107 u88 88),Z141⟩,⟨(R u20 Z1008 20),Z4734,Z7728,(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),Z6376,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4026,Z7259,Z354⟩,⟨(R u20 Z1206 20),(R Z4851 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1998 u40 40),(R (R Z5628 u103 103) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2916 u61 61),Z6554,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z548,Z4230,(R (R Z7511 u64 64) u88 88),Z548⟩,⟨Z1369,(R Z4994 u103 103),Z1369,Z1369⟩,⟨Z2239,(R Z5803 u120 120),Z2239,Z2239⟩,⟨Z3195,Z6748,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z783 16),Z4492,Z7630,(R u16 Z783 16)⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6078,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z6897,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z6957,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4539 u120 120),(R (R Z7659 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5290 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R Z6186 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3859,Z7167,(R u14 Z255 14)⟩,⟨Z1116,Z4777,(R Z7822 u64 64),Z1116⟩,⟨Z1782,(R Z5534 u103 103),Z1782,Z1782⟩,⟨Z2743,Z6430,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z4068,Z7321,(R u65 Z446 65)⟩,⟨(R u29 Z1261 29),Z4887,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z5673,Z2136,Z2136⟩,⟨Z2989,Z6648,Z2989,Z2989⟩⟩,⟨⟨Z574,(R Z4340 u103 103),Z7555,Z574⟩,⟨Z1405,(R Z5031 u103 103),Z1405,Z1405⟩,⟨Z2281,Z5855,Z2281,Z2281⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6806 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z6989,(R u65 Z64 65)⟩,⟨Z953,(R Z4628 u103 103),(R Z7682 u88 88),Z953⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R Z6232 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,Z7210,(R Z295 u78 78)⟩,⟨(R Z1147 u88 88),Z4813,(R Z7841 u64 64),(R Z1147 u88 88)⟩,⟨(R u100 Z1860 100),Z5567,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2784 u120 120),(R Z6474 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z495,Z4102,(R Z7369 u64 64),Z495⟩,⟨Z1327,(R Z4933 u120 120),Z1327,Z1327⟩,⟨Z2182,Z5700,Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),Z6682,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4396,(R Z7576 u88 88),Z606⟩,⟨(R u20 Z1421 20),(R Z5214 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2320 109),Z5986,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,(R (R Z6828 u64 64) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,Z7032,(R u1 Z104 1)⟩,⟨(R u20 Z996 20),Z4676,Z7715,(R u20 Z996 20)⟩,⟨(R u16 Z1612 16),(R Z5456 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2574,Z6288,Z2574,Z2574⟩⟩,⟨⟨Z331,Z4004,Z7238,Z331⟩,⟨Z1186,Z4833,Z1186,Z1186⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),Z6518,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z529,Z4209,Z7498,Z529⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨Z2211,Z5738,Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),Z6729,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4451,Z7616,(R u16 Z729 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5236,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6022,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3463,(R Z6877 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3764,(R Z7116 u88 88),(R u100 Z176 100)⟩,⟨(R u29 Z1044 29),Z4739,Z7735,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4031,(R Z7277 u64 64),Z359⟩,⟨Z1210,(R Z4855 u120 120),Z1210,Z1210⟩,⟨Z2003,(R Z5634 u120 120),Z2003,Z2003⟩,⟨(R u113 Z2933 113),Z6576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,(R Z4237 u120 120),Z7517,Z555⟩,⟨Z1382,Z5000,Z1382,Z1382⟩,⟨Z2243,(R Z5812 u120 120),Z2243,Z2243⟩,⟨Z3205,Z6758,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z787 16),(R Z4498 u120 120),(R Z7634 u88 88),(R u16 Z787 16)⟩,⟨(R u93 Z1488 93),(R Z5260 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6088,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3551,Z6907,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R Z6971 u88 88),(R u65 Z31 65)⟩,⟨Z926,Z4548,(R Z7670 u88 88),Z926⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5296,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2510 113),Z6200,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3866,Z7175,Z263⟩,⟨Z1120,Z4782,Z7827,Z1120⟩,⟨(R u100 Z1799 100),(R Z5538 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2749,Z6444,Z2749,Z2749⟩⟩,⟨⟨Z459,Z4078,(R Z7336 u88 88),Z459⟩,⟨(R u93 Z1286 93),(R Z4894 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R Z5680 u103 103),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z6656,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z580,Z4352,Z7559,Z580⟩,⟨Z1409,Z5037,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,Z6813,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z6997,(R u65 Z68 65)⟩,⟨Z980,(R (R Z4635 u103 103) u120 120),(R (R Z7686 u64 64) u88 88),Z980⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5434,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6246 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3954,Z7221,Z300⟩,⟨Z1154,(R Z4818 u103 103),(R Z7847 u64 64),Z1154⟩,⟨(R u100 Z1864 100),Z5575,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2795 63),(R Z6484 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z505,Z4114,(R Z7382 u64 64),Z505⟩,⟨Z1332,Z4957,Z1332,Z1332⟩,⟨Z2186,Z5719,Z2186,Z2186⟩,⟨(R Z3051 u127 127),(R Z6708 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4404,Z7582,(R Z613 u80 80)⟩,⟨Z1425,(R Z5218 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z5994,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z6837,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7066,(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),(R Z4693 u120 120),Z7719,(R u20 Z1000 20)⟩,⟨Z1645,(R Z5473 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2587 49),(R Z6354 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z4008,Z7245,Z343⟩,⟨(R Z1197 u88 88),Z4840,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1953 104),(R Z5617 u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2853,(R Z6532 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z539,Z4218,(R Z7502 u88 88),Z539⟩,⟨Z1355,Z4982,Z1355,Z1355⟩,⟨Z2229,Z5745,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6737,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4464,Z7620,(R Z773 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5241,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z6030,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3810,Z7124,(R u100 Z185 100)⟩,⟨(R u93 Z1076 93),Z4744,(R Z7762 u64 64),(R u93 Z1076 93)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6400 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4035 u120 120),(R Z7286 u64 64),(R u16 Z367 16)⟩,⟨(R u20 Z1214 20),Z4870,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5641,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2946,Z6584,Z2946,Z2946⟩⟩,⟨⟨Z560,Z4246,Z7525,Z560⟩,⟨Z1386,Z5006,Z1386,Z1386⟩,⟨(R u60 Z2252 60),(R Z5823 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3209,Z6775,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4519,(R Z7639 u88 88),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1492 93),(R Z5264 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3568,Z6922,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z6946,(R u65 Z20 65)⟩,⟨(R u16 Z802 16),Z4528,(R Z7648 u88 88),(R u16 Z802 16)⟩,⟨(R u93 Z1497 93),Z5280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2466 104),Z6146,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,Z7152,(R u65 Z226 65)⟩,⟨Z1096,Z4769,Z7782,Z1096⟩,⟨(R Z1735 u36 36),(R Z5517 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2714 113),Z6410,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4044,(R Z7292 u64 64),(R u104 Z392 104)⟩,⟨(R u20 Z1219 20),(R Z4877 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2090 45),(R Z5655 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2959 60),Z6630,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,Z4322,Z7537,Z565⟩,⟨Z1393,Z5022,Z1393,Z1393⟩,⟨Z2269,Z5838,Z2269,Z2269⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6795,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z6978 u88 88),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4604,(R Z7675 u88 88),(R Z932 u84 84)⟩,⟨(R u93 Z1530 93),Z5305,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6214,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3876,Z7182,Z276⟩,⟨Z1139,Z4804,(R Z7832 u64 64),Z1139⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5554,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2769,(R Z6454 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z475,(R Z4092 u103 103),Z7346,Z475⟩,⟨Z1307,Z4925,Z1307,Z1307⟩,⟨Z2159,Z5687,Z2159,Z2159⟩,⟨(R u60 Z3003 60),Z6666,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z593,Z4370,(R Z7566 u64 64),Z593⟩,⟨Z1414,Z5049,Z1414,Z1414⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5968,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3333,(R Z6818 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7019,Z88⟩,⟨Z988,Z4652,Z7698,Z988⟩,⟨(R u93 Z1581 93),Z5441,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6268,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z316,Z3984,(R Z7227 u88 88),Z316⟩,⟨Z1167,Z4824,Z1167,Z1167⟩,⟨(R u45 Z1886 45),Z5589,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2805 63),Z6494,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4199,(R Z7397 u64 64),(R Z510 u78 78)⟩,⟨Z1342,(R Z4962 u120 120),Z1342,Z1342⟩,⟨Z2197,(R Z5726 u103 103),Z2197,Z2197⟩,⟨(R u60 Z3061 60),Z6718,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4426,Z7591,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5227 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z6867,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7095 u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),Z4704,Z7725,(R u20 Z1005 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5481 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4020 u103 103),Z7251,(R Z351 u103 103)⟩,⟨Z1203,(R Z4845 u120 120),Z1203,Z1203⟩,⟨Z1989,Z5623,Z1989,Z1989⟩,⟨(R (R Z2866 u40 40) u64 64),Z6548,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z545,Z4226,(R Z7508 u88 88),Z545⟩,⟨Z1360,(R Z4987 u120 120),Z1360,Z1360⟩,⟨Z2236,Z5796,Z2236,Z2236⟩,⟨(R (R Z3181 u61 61) u64 64),Z6744,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4486,Z7627,(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1474 29),(R Z5250 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6058,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,Z6894,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z6952,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4535,(R Z7654 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 Z2478 104),Z6170,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3840,Z7159,(R u65 Z239 65)⟩,⟨Z1108,Z4773,Z7819,Z1108⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨Z2734,Z6424,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4062,Z7313,(R u65 Z434 65)⟩,⟨Z1254,Z4883,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z5659 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2966,Z6640,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z570 16),Z4334,Z7550,(R u16 Z570 16)⟩,⟨Z1401,Z5027,Z1401,Z1401⟩,⟨Z2275,Z5845,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),Z6803,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z6985,(R u1 Z45 1)⟩,⟨(R u20 Z941 20),Z4616,(R Z7679 u88 88),(R u20 Z941 20)⟩,⟨(R Z1552 u78 78),(R Z5423 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2519 113),Z6224,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z3880,Z7204,Z289⟩,⟨(R Z1144 u88 88),Z4808,Z7838,(R Z1144 u88 88)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5562 u103 103) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2781 u120 120),(R Z6468 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z483,Z4099,(R Z7352 u64 64),Z483⟩,⟨Z1321,Z4930,Z1321,Z1321⟩,⟨Z2172,(R Z5694 u120 120),Z2172,Z2172⟩,⟨(R u63 Z3016 63),Z6676,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z600,(R Z4391 u103 103),(R Z7573 u88 88),Z600⟩,⟨(R u20 Z1418 20),Z5210,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2317 109),Z5980,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,(R Z6825 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7024,(R u1 Z101 1)⟩,⟨(R u20 Z993 20),Z4666,Z7712,(R u20 Z993 20)⟩,⟨(R u93 Z1593 93),Z5448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z323,Z3996,(R Z7234 u88 88),Z323⟩,⟨Z1172,(R Z4830 u103 103),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5594 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6510,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,Z4206,Z7495,Z519⟩,⟨Z1346,Z4970,Z1346,Z1346⟩,⟨Z2204,Z5732,Z2204,Z2204⟩,⟨(R u60 Z3068 60),Z6726,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4446,Z7612,(R u16 (R u14 Z686 14) 16)⟩,⟨Z1442,(R Z5231 u120 120),Z1442,Z1442⟩,⟨(R u45 Z2335 45),Z6016,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R Z6873 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3761,(R Z7112 u88 88),(R Z163 u36 36)⟩,⟨(R u20 Z1009 20),Z4736,(R Z7729 u64 64),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z6378,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4027,Z7273,(R u16 Z355 16)⟩,⟨(R u20 Z1207 20),Z4852,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1999 u40 40),(R Z5630 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2921 113),Z6560,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,Z4234,Z7513,Z550⟩,⟨Z1374,Z4996,Z1374,Z1374⟩,⟨Z2240,Z5805,Z2240,Z2240⟩,⟨Z3197,(R Z6752 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z784 16),Z4494,(R Z7631 u64 64),(R u16 Z784 16)⟩,⟨(R u93 Z1485 93),(R Z5254 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z6080,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3540,Z6903,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z6959 u88 88),(R u65 Z28 65)⟩,⟨Z883,(R Z4540 u120 120),(R Z7667 u88 88),Z883⟩,⟨(R u29 Z1505 29),Z5292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6190,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3860,Z7168,(R u14 Z256 14)⟩,⟨Z1117,Z4778,Z7824,Z1117⟩,⟨Z1783,Z5535,Z1783,Z1783⟩,⟨Z2746,Z6434,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z447 65),Z4070,Z7330,(R u65 Z447 65)⟩,⟨(R u29 Z1266 29),Z4889,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2138,Z5674,Z2138,Z2138⟩,⟨Z2990,(R Z6650 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),Z4346,(R Z7556 u64 64),(R u16 Z576 16)⟩,⟨Z1406,(R (R Z5032 u103 103) u120 120),Z1406,Z1406⟩,⟨(R u100 Z2283 100),(R Z5858 u120 120),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3318,Z6807,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z6990,(R u65 Z65 65)⟩,⟨Z954,(R Z4631 u103 103),(R Z7683 u88 88),Z954⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5427 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3884,Z7216,(R Z297 u78 78)⟩,⟨Z1148,Z4814,(R Z7842 u64 64),Z1148⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5568 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2785,(R Z6476 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z499,Z4103,Z7377,Z499⟩,⟨Z1328,Z4935,Z1328,Z1328⟩,⟨Z2183,(R Z5703 u120 120),Z2183,Z2183⟩,⟨(R (R Z3048 u124 124) u127 127),Z6692,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4399,(R (R Z7577 u64 64) u88 88),Z607⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5215,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2321 109),Z5988,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z6832,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R Z7033 u64 64),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),(R Z4680 u120 120),Z7716,(R u20 Z997 20)⟩,⟨(R u16 Z1623 16),Z5458,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2575,(R Z6292 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z332,Z4005,Z7239,Z332⟩,⟨Z1193,(R Z4834 u120 120),Z1193,Z1193⟩,⟨(R Z1945 u40 40),Z5603,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2841,Z6524,Z2841,Z2841⟩⟩,⟨⟨Z531,Z4210,Z7499,Z531⟩,⟨Z1352,(R Z4975 u120 120),Z1352,Z1352⟩,⟨Z2212,(R Z5739 u120 120),Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),Z6734,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),Z4452,(R Z7617 u64 64),(R Z750 u13 13)⟩,⟨(R Z1462 u124 124),Z5238,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6024,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3465,Z6878,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3765,(R (R Z7117 u64 64) u88 88),Z178⟩,⟨(R u29 Z1050 29),Z4740,Z7752,(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5495 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,Z6390,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z361 16),Z4032,Z7280,(R u16 Z361 16)⟩,⟨Z1211,Z4857,Z1211,Z1211⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5636,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2934 113),Z6578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,(R Z4238 u120 120),Z7519,Z556⟩,⟨Z1383,Z5003,Z1383,Z1383⟩,⟨(R u60 Z2245 60),(R Z5817 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3206,(R Z6763 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4500 u120 120),(R Z7636 u88 88),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1489 93),Z5261,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6102,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3563,Z6910,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R Z6972 u88 88),(R u65 Z32 65)⟩,⟨Z927,(R Z4591 u103 103),(R Z7671 u88 88),Z927⟩,⟨(R u29 Z1509 29),Z5298,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6206,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3868,(R Z7176 u88 88),(R u14 Z264 14)⟩,⟨Z1121,Z4799,Z7828,Z1121⟩,⟨(R u100 Z1800 100),Z5540,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,(R Z6446 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u14 Z465 14),Z4079,(R Z7339 u88 88),(R u14 Z465 14)⟩,⟨(R u93 Z1287 93),Z4896,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z5681 u103 103),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z6658,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4354 u120 120),(R Z7560 u64 64),(R u16 Z582 16)⟩,⟨Z1410,Z5042,Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z5958,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,Z6814,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z6998,(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R (R Z4636 u103 103) u120 120),(R (R Z7687 u64 64) u88 88),(R Z983 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5435 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6250,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3974,Z7222,Z308⟩,⟨Z1155,Z4819,Z7849,Z1155⟩,⟨(R u100 Z1868 100),(R Z5577 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 Z2796 63),(R Z6486 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4116,Z7386,(R Z506 u78 78)⟩,⟨Z1333,(R Z4958 u103 103),Z1333,Z1333⟩,⟨Z2187,Z5720,Z2187,Z2187⟩,⟨(R u60 Z3054 60),(R Z6710 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4406 u120 120),Z7583,(R Z614 u80 80)⟩,⟨(R u60 Z1426 60),Z5220,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),Z5996,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z6838 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7082,(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),(R Z4694 u120 120),Z7720,(R u20 Z1001 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5474,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6356 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z4015,Z7246,Z347⟩,⟨(R Z1198 u88 88),(R Z4841 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1954 104),Z5618,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6534,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z541,Z4219,(R Z7503 u88 88),Z541⟩,⟨Z1356,(R Z4983 u103 103),Z1356,Z1356⟩,⟨Z2230,(R Z5748 u120 120),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6739,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4470,Z7621,(R Z774 u80 80)⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6046,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3816,Z7125,(R Z188 u84 84)⟩,⟨(R u93 Z1077 93),Z4745,(R Z7768 u64 64),(R u93 Z1077 93)⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6402 u88 88),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4036 u120 120),Z7288,(R u16 Z370 16)⟩,⟨Z1215,Z4871,Z1215,Z1215⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5643 u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z2949 60),Z6588,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z561,Z4247,Z7528,Z561⟩,⟨Z1388,Z5007,Z1388,Z1388⟩,⟨(R u60 Z2254 60),(R (R Z5824 u103 103) u120 120),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6777,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4520,(R Z7640 u88 88),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1493 93),Z5266,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z6122 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z6947 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4531,(R Z7649 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5281 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2469 104),Z6154,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7154,(R u65 Z227 65)⟩,⟨Z1102,Z4770,Z7784,Z1102⟩,⟨(R Z1736 u36 36),Z5521,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2719 113),Z6414,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4054,(R Z7308 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1220 20),(R Z4878 u103 103),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2110 109),Z5656,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),Z6632,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4324,Z7546,(R u16 Z566 16)⟩,⟨Z1394,Z5023,Z1394,Z1394⟩,⟨(R u100 Z2270 100),(R Z5839 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3306,Z6799,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z6979 u88 88),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R Z4607 u120 120),(R Z7676 u88 88),(R Z933 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5308 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6216,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3877,(R Z7187 u64 64),Z277⟩,⟨Z1140,(R Z4805 u103 103),Z7834,Z1140⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5559 u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2778,(R Z6458 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z476 14),Z4094,Z7347,(R u14 Z476 14)⟩,⟨Z1309,Z4926,Z1309,Z1309⟩,⟨Z2161,Z5688,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6668,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z594,Z4374,(R Z7567 u88 88),Z594⟩,⟨(R u20 Z1415 20),(R Z5052 u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2313 109),Z5974,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R Z6822 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7020,(R u1 Z90 1)⟩,⟨(R u20 Z990 20),Z4655,Z7699,(R u20 Z990 20)⟩,⟨(R u93 Z1582 93),Z5443,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z3990,(R Z7228 u88 88),Z317⟩,⟨Z1169,Z4826,Z1169,Z1169⟩,⟨Z1894,(R Z5590 u103 103),Z1894,Z1894⟩,⟨(R u63 Z2807 63),Z6496,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z511 u78 78),Z4200,(R Z7489 u88 88),(R Z511 u78 78)⟩,⟨Z1343,Z4966,Z1343,Z1343⟩,⟨Z2198,(R Z5727 u103 103),Z2198,Z2198⟩,⟨(R u60 Z3062 60),(R Z6719 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4438 u103 103),Z7598,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),Z5228,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2332 45),Z6010,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R Z6868 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7101,(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R Z4714 u120 120),(R Z7726 u64 64),(R u20 Z1006 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6368,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4022,Z7254,(R Z352 u103 103)⟩,⟨Z1204,Z4847,Z1204,Z1204⟩,⟨Z1993,(R Z5626 u103 103),Z1993,Z1993⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩,⟨⟨Z546,Z4227,(R Z7509 u88 88),Z546⟩,⟨Z1362,Z4991,Z1362,Z1362⟩,⟨Z2237,(R Z5798 u120 120),Z2237,Z2237⟩,⟨(R (R Z3182 u61 61) u64 64),Z6745,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4490,Z7628,(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1477 29),Z5251,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),Z6062,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z6953,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4536,(R Z7656 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5287 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z6178,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z244,Z3854,Z7160,Z244⟩,⟨Z1111,Z4775,Z7820,Z1111⟩,⟨Z1763,(R Z5528 u120 120),Z1763,Z1763⟩,⟨Z2737,Z6426,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z440 65),Z4064,Z7318,(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z4884,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5661,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6644,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z571 16),Z4336,Z7552,(R u16 Z571 16)⟩,⟨Z1402,(R Z5029 u103 103),Z1402,Z1402⟩,⟨(R u100 Z2277 100),(R Z5848 u120 120),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6804,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z6986,(R u65 Z62 65)⟩,⟨(R u20 Z944 20),(R Z4626 u103 103),(R Z7680 u88 88),(R u20 Z944 20)⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z6228,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3881,Z7205,Z292⟩,⟨(R Z1145 u88 88),(R Z4809 u120 120),(R Z7839 u64 64),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5564 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2782 u120 120),(R Z6470 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z488,Z4100,(R Z7361 u64 64),Z488⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨Z2175,Z5696,Z2175,Z2175⟩,⟨(R u63 Z3018 63),Z6678,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z601,(R Z4392 u103 103),(R Z7574 u88 88),Z601⟩,⟨Z1419,Z5211,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z5982 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R Z6826 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7025,(R u1 Z102 1)⟩,⟨(R u20 Z994 20),Z4668,Z7713,(R u20 Z994 20)⟩,⟨(R Z1604 u127 127),Z5449,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2557 113),Z6282,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3998,(R Z7235 u88 88),Z328⟩,⟨Z1173,Z4831,Z1173,Z1173⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6512,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4207,Z7496,Z522⟩,⟨Z1347,(R Z4971 u103 103),Z1347,Z1347⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨(R u60 Z3072 60),Z6727,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4448,Z7614,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1445,Z5233,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6018,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3460,Z6874,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3762,(R Z7114 u88 88),Z172⟩,⟨(R u20 Z1011 20),Z4737,Z7730,(R u20 Z1011 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z6380,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z4028,Z7275,Z356⟩,⟨(R u20 Z1208 20),Z4853,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2001 u40 40),Z5632,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2927 113),(R Z6566 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,Z4235,Z7515,Z551⟩,⟨Z1375,Z4997,Z1375,Z1375⟩,⟨Z2241,(R Z5807 u120 120),Z2241,Z2241⟩,⟨Z3198,Z6753,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z785 16),Z4495,(R Z7632 u64 64),(R u16 Z785 16)⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6082,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3542,Z6904,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,Z6961,(R u65 Z29 65)⟩,⟨(R u20 Z894 20),Z4546,(R Z7668 u88 88),(R u20 Z894 20)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5293,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3861,(R Z7169 u64 64),(R u14 Z261 14)⟩,⟨Z1118,Z4779,Z7825,Z1118⟩,⟨(R Z1788 u36 36),Z5536,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2747,Z6438,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z452 65),Z4074,(R Z7331 u64 64),(R u65 Z452 65)⟩,⟨(R u29 Z1267 29),(R Z4890 u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2144,Z5675,Z2144,Z2144⟩,⟨Z2991,(R Z6652 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),Z4350,Z7557,(R u16 Z577 16)⟩,⟨Z1407,(R Z5034 u103 103),Z1407,Z1407⟩,⟨(R u100 Z2286 100),(R Z5864 u120 120),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3319,Z6811,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z6994,(R u65 Z66 65)⟩,⟨Z962,(R Z4632 u103 103),(R (R Z7684 u64 64) u88 88),Z962⟩,⟨(R u29 Z1564 29),Z5431,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3885,Z7217,(R Z298 u78 78)⟩,⟨Z1149,Z4815,(R Z7845 u64 64),Z1149⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5572,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2786 u120 120),(R Z6478 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z500,Z4104,Z7379,Z500⟩,⟨Z1329,Z4952,Z1329,Z1329⟩,⟨Z2184,(R Z5717 u103 103),Z2184,Z2184⟩,⟨(R Z3049 u124 124),(R Z6700 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z611,Z4402,Z7579,Z611⟩,⟨(R u60 Z1423 60),Z5216,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),Z5990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7059,(R u65 Z116 65)⟩,⟨(R u20 Z998 20),Z4686,(R Z7717 u64 64),(R u20 Z998 20)⟩,⟨(R Z1628 u64 64),Z5459,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4006,Z7241,Z334⟩,⟨(R Z1195 u88 88),Z4836,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5604 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2844,Z6526,Z2844,Z2844⟩⟩,⟨⟨Z532,Z4211,(R Z7500 u64 64),Z532⟩,⟨Z1353,Z4977,Z1353,Z1353⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R (R u60 Z3078 60) u64 64),Z6735,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4454 u120 120),Z7618,(R Z771 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5239 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6026 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3469,Z6879,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3773,Z7121,(R u100 Z180 100)⟩,⟨(R u29 Z1051 29),Z4742,Z7757,(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z6394,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),(R Z4033 u120 120),Z7281,(R u16 Z364 16)⟩,⟨(R u20 Z1212 20),(R Z4868 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5638,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,(R Z4239 u120 120),Z7520,Z557⟩,⟨Z1384,(R Z5004 u103 103),Z1384,Z1384⟩,⟨Z2246,(R Z5818 u103 103),Z2246,Z2246⟩,⟨Z3207,Z6768,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4506,(R Z7637 u88 88),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6106,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3564,Z6911,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3639,(R Z6975 u88 88),(R u65 Z34 65)⟩,⟨Z928,Z4596,(R (R Z7672 u64 64) u88 88),Z928⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5299 u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),Z6208,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3873,Z7177,(R u14 Z265 14)⟩,⟨Z1127,Z4800,(R Z7829 u64 64),Z1127⟩,⟨(R Z1817 u103 103),(R Z5551 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2752,(R Z6448 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z466 14),Z4080,(R Z7341 u88 88),(R u14 Z466 14)⟩,⟨(R u93 Z1292 93),(R Z4899 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5682 u103 103),Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z6660,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4356 u120 120),Z7562,(R u16 Z583 16)⟩,⟨Z1411,(R Z5043 u120 120),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z5962,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z6815,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7003,(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R Z4642 u103 103),Z7688,(R Z984 u84 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5437,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),Z6252,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3976,Z7223,Z309⟩,⟨Z1158,Z4820,(R Z7851 u64 64),Z1158⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2797,(R Z6488 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z507 u78 78),Z4194,(R Z7387 u64 64),(R Z507 u78 78)⟩,⟨Z1335,Z4959,Z1335,Z1335⟩,⟨Z2188,(R Z5721 u120 120),Z2188,Z2188⟩,⟨(R u60 Z3055 60),(R Z6712 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4408 u120 120),Z7585,(R Z616 u80 80)⟩,⟨(R u20 Z1427 20),Z5222,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2328 109),Z6002,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z6864,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R Z7083 u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),(R Z4695 u120 120),Z7721,(R u20 Z1002 20)⟩,⟨(R Z1654 u88 88),Z5475,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4016,(R Z7247 u64 64),(R Z348 u103 103)⟩,⟨(R Z1199 u88 88),Z4842,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1963 104),Z5619,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2862 u64 64),Z6536,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z542,(R Z4222 u103 103),(R Z7505 u88 88),Z542⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨Z2231,(R Z5789 u103 103),Z2231,Z2231⟩,⟨Z3158,Z6741,Z3158,Z3158⟩⟩,⟨⟨Z776,Z4471,(R Z7622 u64 64),Z776⟩,⟨(R u29 Z1469 29),(R Z5243 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6050,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3510,(R Z6889 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z194,Z3817,Z7126,Z194⟩,⟨(R u93 Z1082 93),Z4746,Z7776,(R u93 Z1082 93)⟩,⟨Z1730,(R Z5513 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2682 49),(R Z6404 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4041,(R Z7289 u64 64),Z380⟩,⟨Z1216,(R Z4872 u120 120),Z1216,Z1216⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u60 Z2950 60),Z6592,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z562,Z4314,Z7532,Z562⟩,⟨Z1389,(R Z5008 u120 120),Z1389,Z1389⟩,⟨(R u60 Z2258 60),(R Z5826 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6778 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4522 u103 103),(R Z7641 u88 88),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1494 93),(R Z5277 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6124 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3572,Z6926,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37134 ok37134)
