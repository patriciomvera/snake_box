import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s28412 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 810737552788455440) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 7895990175650529263644) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 91268592222216) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 12348489776) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 1008913529384468508) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 7822338317239982850094) (lf 1433647) (lf 1433647)) (node (lf 123159329734800) (lf 9002947931467330224136) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 1098968476816900132) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854089) (lf 117653516124227) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623063) (lf 698140415144149006) (lf 3825623063) (lf 3825623063)) (node (lf 9076770979996205891734) (lf 118756785979406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375385) (lf 1062968266563715120) (lf 3375385) (lf 3375385))) (node (node (lf 118207768879239) (lf 8265006115321614434320) (lf 118207768879239) (lf 118207768879239)) (node (lf 70922862534705) (lf 127553751547952) (lf 70922862534705) (lf 70922862534705)) (node (lf 70925010280529) (lf 114359276273686) (lf 70925010280529) (lf 70925010280529)) (lf 3457359))) (node (node (node (lf 1335443) (lf 963877532305375248) (lf 1335443) (lf 1335443)) (node (lf 3825524773) (lf 1008892084880998428) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939109294114947084) (lf 8560027915313891016712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 135252279214136) (lf 7315742797) (lf 7315742797))) (node (node (lf 24740957921293) (lf 1008900885470511148) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 7896125296833490157620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 7305550241306580729868) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443449529) (lf 828753594659766310) (lf 16443449529) (lf 16443449529))) (node (node (lf 936828446616682632) (lf 1008922871206674499) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543129) (lf 1098963531162615828) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210304249880) (lf 7674728318260832927758) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326245) (lf 936849886153408568) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846101) (lf 7526974227183351070744) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 972886381565771846) (lf 680003) (lf 680003)) (node (lf 843843) (lf 7969741119849947774998) (lf 843843) (lf 843843)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 918823944382414872) (lf 13221568645) (lf 13221568645)) (node (lf 7046897713) (lf 7896017206044386557996) (lf 7046897713) (lf 7046897713)) (node (lf 8707854109071898132620) (lf 972852292208689160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 13288603718) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 107214463893556) (lf 95118293082253) (lf 95118293082253)) (node (lf 434227) (lf 963886874261880904) (lf 434227) (lf 434227)) (node (lf 9003002018649834406084) (lf 828739301008605196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15973728446) (lf 936839990548758566) (lf 15973728446) (lf 15973728446))) (node (node (lf 46731190542357) (lf 6641530507245635469328) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 13959913552) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 9002686729286012026900) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 9076843027138708570180) (lf 3359031) (lf 3359031))) (node (node (lf 972878684850667656) (lf 7895990173451506008088) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1026937276495052932) (lf 7305541231908302716936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 7969885235038023893014) (lf 1925283) (lf 1925283)) (lf 3309933))) (node (node (node (lf 10134610055) (lf 864776894858919964) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 8265105209906579554348) (lf 59926403964941) (lf 59926403964941)) (node (lf 1504262753647902734) (lf 8560172030501967134728) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986896979) (lf 135255903092846) (lf 7986896979) (lf 7986896979))) (node (node (lf 139279) (lf 954870336271843392) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337380) (lf 1071941932593037320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617969311018801217558) (lf 9003056020057410568204) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3514795) (lf 101163660148784) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 7084333429808762830864) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 1107975678689460260) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 81372450783252) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1108019657342632052) (lf 3547567) (lf 3547567))) (node (node (lf 19193315342) (lf 8265060162915189489688) (lf 19193315342) (lf 19193315342)) (node (lf 40136939708425) (lf 6124985639985762959368) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 114360215797796) (lf 16443613413) (lf 16443613413)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 79169669324816) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 7527082315773431414812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 876619) (lf 108860778528776) (lf 876619) (lf 876619)) (node (lf 15503777959) (lf 14496235568) (lf 15503777959) (lf 15503777959))) (node (node (lf 83572548509830) (lf 810742495423397932) (lf 83572548509830) (lf 83572548509830)) (node (lf 26941189316623) (lf 8265096203806836424750) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 8707836055084459556872) (lf 5839151123) (lf 5839151123)) (node (lf 2023655) (lf 828752499980042276) (lf 2023655) (lf 2023655))) (node (node (lf 44531361882121) (lf 954875282128011340) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422871575) (lf 828747553117241358) (lf 3422871575) (lf 3422871575)) (node (lf 53332287348821) (lf 135249460641806) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 127551939608624) (lf 3391773) (lf 3391773))) (node (node (lf 963853893275631750) (lf 1008885487811231760) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441222253865304112) (lf 135250333057072) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 1585337444088905808) (lf 130851950936086) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3375445))) (node (node (node (lf 872488965) (lf 702645109250031640) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 8265096193911231774748) (lf 3288653833) (lf 3288653833)) (node (lf 130305886871749) (lf 747672308155727880) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 118760409858116) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932933) (lf 864786796906020910) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 918839882200711232) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 91268860657676) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306548920) (lf 1044926379994775590) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 85222217875478) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 7969885230639977381902) (lf 15101272279) (lf 15101272279)) (node (lf 3457325) (lf 9002902928456405270596) (lf 3457325) (lf 3457325))) (node (node (lf 10330573028832560988168) (lf 6641602569237720039448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1728707) (lf 1107994370387132486) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 972859988790083606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 954846689523949592) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 7822284272944942678060) (lf 3154485291) (lf 3154485291)) (node (lf 5436432399) (lf 1098953083654111240) (lf 5436432399) (lf 5436432399)) (node (lf 16040960233) (lf 135253889826896) (lf 16040960233) (lf 16040960233))) (node (node (lf 112710479093893) (lf 963869287243235380) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 8265105227498765598796) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 8560117989505461846028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 972868787567788070) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 15973179502) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 107762072190996) (lf 1827027) (lf 1827027)) (node (lf 3522871) (lf 9002947965552190685254) (lf 3522871) (lf 3522871))) (node (node (lf 1269899) (lf 7527082313574408159256) (lf 1269899) (lf 1269899)) (node (lf 4899528711) (lf 78074452492296) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 8560226081394077073430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 107212853280796) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 7822230230848925761582) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 882780302345797640) (lf 5436448785) (lf 5436448785)) (node (lf 1108019665060905138) (lf 16509829238) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 96216999387275) (lf 963877535526600768) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 738675560435449868) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 6051207674188580175886) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 1044942872669356080) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957885309074) (lf 7895990169053459496976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499741) (lf 882796796832153638) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 9076626827968315326484) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 19193315342) (lf 6641602571436743295004) (lf 19193315342) (lf 19193315342)) (node (lf 57730333745223) (lf 8707529810309797806088) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 134151425392676) (lf 16443547813) (lf 16443547813)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 918813493921341456) (lf 1597573) (lf 1597573)) (node (lf 319495) (lf 864776895194464284) (lf 319495) (lf 319495)) (node (lf 1679437) (lf 129751499767816) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 16375513136) (lf 1908965) (lf 1908965))) (node (node (lf 2885804043) (lf 107213927022636) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 7822284277342989189172) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 8707908112678497615880) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 7969885242734605287460) (lf 16577896681) (lf 16577896681))) (node (node (lf 10035389073414974177288) (lf 963882476215304259) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1396180759429398550) (lf 1071941932995690510) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 53332287348761) (lf 7969732108252646506510) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 7896161305839299887120) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304824) (lf 1071957876786708536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 6125057705276382412822) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 783715955561054232) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 7527055302971760164908) (lf 7046750217) (lf 7046750217)) (node (lf 114912724033677) (lf 7969741112153366380552) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 135253084520516) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720907) (lf 963865983540813870) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 7822338327135587500096) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 127552744914956) (lf 119311307530437) (lf 119311307530437)) (node (lf 8658002029) (lf 7969822193439333613606) (lf 8658002029) (lf 8658002029))) (node (node (lf 12013707411) (lf 7084234350616960499728) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1044920335768289302) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 936826796409225230) (lf 123709622493337) (lf 123709622493337)) (node (lf 3506479) (lf 8707800059272789360708) (lf 3506479) (lf 3506479))) (node (node (lf 101715094462601) (lf 7822194189957278826520) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 1107999867945271376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 7305739397988488773654) (lf 1876163) (lf 1876163)) (lf 3539297))) (node (node (node (lf 1543577607) (lf 1008895936929988632) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 954857684640268332) (lf 11611234443) (lf 11611234443)) (node (lf 7449698375) (lf 7305739390291907379208) (lf 7449698375) (lf 7449698375)) (node (lf 15973843176) (lf 135254426697816) (lf 15973843176) (lf 15973843176))) (node (node (lf 7526974222789667537028) (lf 1008913530995081268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 738675560167014408) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254355) (lf 8560172032700990390284) (lf 65426915254355) (lf 65426915254355)) (node (lf 3260675) (lf 1098969577134391334) (lf 3260675) (lf 3260675))) (node (node (lf 99516071190675) (lf 6641602564839673528336) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 90170355744804) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 127553281785876) (lf 1728667) (lf 1728667)) (node (lf 3473723) (lf 972886379753832518) (lf 3473723) (lf 3473723))) (node (node (lf 1279072875734867980) (lf 7527136356769936703512) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 127008023044231) (lf 7231763262812585050120) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 972859991474765846) (lf 7315693637) (lf 7315693637)) (lf 3277173))) (node (node (node (lf 1677795335) (lf 954852741669879836) (lf 1677795335) (lf 1677795335)) (node (lf 90673421238057828838834188) (lf 7527136368864564609070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 8707754990291166740488) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 8560036937906308562980) (lf 16443662549) (lf 16443662549))) (node (node (lf 783705509597364358) (lf 1008913531800387648) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322458773) (lf 882790748511567884) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 7674521152677973508110) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 1044943972181000240) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 7527082309176361648144) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1062940781927301158) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8560226080294565445652) (lf 15101304989) (lf 15101304989)) (lf 3260743)) (node (node (lf 1351843) (lf 7822194192156302082076) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 7231799291609604079624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 101166210285606) (lf 7449927751) (lf 7449927751)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 954852740864573456) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 6125057697579801018376) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 114361557975096) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 954857689941966892) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013457934) (lf 954862082686779444) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8929188018558074372242) (lf 1071931486695702536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577798329) (lf 972867688056160292) (lf 16577798329) (lf 16577798329))) (node (node (lf 114908697059465) (lf 1008918479804039244) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543157) (lf 891797948303196180) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 828740400520232974) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473695) (lf 7674737348549831868472) (lf 3473695) (lf 3473695))) (node (node (lf 48929945346057) (lf 6420169582758764707864) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 1044942876092203076) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 8560027923010472411158) (lf 123709958062288) (lf 123709958062288)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 864774695835664408) (lf 4630814725) (lf 4630814725)) (node (lf 3825508361) (lf 7084360466799689891884) (lf 3825508361) (lf 3825508361)) (node (lf 130305886822541) (lf 828737101985349640) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 127556637229126) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112710479093899) (lf 864790095440904244) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416605713) (lf 8265096213702441074752) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 738667307924226060) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711431637323710524) (lf 882796795020214310) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1220629) (lf 7895891089861657165840) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 1269808) (lf 499755) (lf 499755)) (node (lf 761939) (lf 6124994653782087483412) (lf 761939) (lf 761939)) (node (lf 3391797) (lf 8560262135479863541828) (lf 3391797) (lf 3391797))) (node (node (lf 119309428007049) (lf 7084333434206809341976) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747289221) (lf 5239505895649074839560) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 7674728322658879438870) (lf 1892547) (lf 1892547)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 783712101566103580) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 1504262754050588742) (lf 9002839845076273135624) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 15839592656) (lf 135255500439656) (lf 15839592656) (lf 15839592656))) (node (node (lf 7527046286980976582788) (lf 918839888039215168) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 882790748243132424) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 8560262104693537964044) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 972878680487821360) (lf 3326211) (lf 3326211))) (node (node (lf 99516339658901) (lf 7822194185559232315408) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575917) (lf 972867689868099620) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 9933160468) (lf 6510321749) (lf 6510321749)) (node (lf 3408193) (lf 972891877311971408) (lf 3408193) (lf 3408193))) (node (node (lf 990878240020267148) (lf 918817891968155672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 8559928836122088685576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 11006246948) (lf 15906709733) (lf 15906709733)) (lf 3211639))) (node (node (node (lf 4899151881) (lf 963856087936163868) (lf 4899151881) (lf 4899151881)) (node (lf 1062944631225090188) (lf 918829986596061230) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 891787501600555016) (lf 15101206733) (lf 15101206733)) (node (lf 16443547829) (lf 828752495148138532) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 112163272884296) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1044920335097200652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9529851918) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 972891874627551280) (lf 3195157) (lf 3195157))) (node (node (lf 5838675991) (lf 864770298124697616) (lf 5838675991) (lf 5838675991)) (node (lf 12953575599) (lf 107762541953072) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 10066722838) (lf 15101321431) (lf 15101321431)) (lf 3457357)) (node (node (lf 1351717) (lf 7084333436405832597532) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8559964864919107715080) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 130853024677926) (lf 16577798375) (lf 16577798375)) (lf 774708755769425936))))) (node (node (node (node (node (lf 548875) (lf 864780748316999696) (lf 548875) (lf 548875)) (node (lf 810742502000967812) (lf 8264925057125391384604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135164195684672269221896) (lf 9127198728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 13153894448) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 783720904101576748) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189349415) (lf 7896125293534955274286) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9076734907762302648328) (lf 1728595) (lf 1728595)) (node (lf 1684411689229664342) (lf 1107975676205858852) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 44531361898505) (lf 117660831105096) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825524759) (lf 10403037198) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002144061472918) (lf 127552879132686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408153) (lf 1071975465952673840) (lf 3408153) (lf 3408153))) (node (node (lf 83573018345606) (lf 918813493921644560) (lf 83573018345606) (lf 83573018345606)) (node (lf 1441187618913452080) (lf 129752774836272) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12987084341976316444752) (lf 118757322850326) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3539279))) (node (node (node (lf 1597587) (lf 1008885487811190800) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 7822338307344378200092) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 8707601867903835865096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 12349079608) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 1008900880973979692) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071952929991475342) (lf 8265060178308352278580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 7969633027961332547596) (lf 64327403610181) (lf 64327403610181)) (node (lf 15638143161) (lf 882796790993518630) (lf 15638143161) (lf 15638143161))) (node (node (lf 114358941237388) (lf 1008922877850550356) (lf 114358941237388) (lf 114358941237388)) (node (lf 466969) (lf 10403102742) (lf 466969) (lf 466969)) (node (lf 123709622509781) (lf 7969876223440722624526) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 7674737355146901635140) (lf 3244331) (lf 3244331))) (node (node (lf 48932092846089) (lf 7895909108658213191704) (lf 48932092846089) (lf 48932092846089)) (node (lf 1614019) (lf 1044943975603830854) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 828744798566744086) (lf 876611) (lf 876611)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 918817891968114712) (lf 10000375941) (lf 10000375941)) (node (lf 7046832137) (lf 8264952087519248678956) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 1044909887320358920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 118761215164496) (lf 1958063) (lf 1958063))) (node (node (lf 112710479126669) (lf 918833290969448500) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187603) (lf 1008923970718318664) (lf 3557187603) (lf 3557187603)) (node (lf 8117540287063797563540) (lf 972854491231944716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135255903944894) (lf 8560262118987189125158) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 46732801155093) (lf 7084252365015470014480) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 14496784472) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 90169885884436) (lf 1810643) (lf 1810643)) (node (lf 3408183) (lf 7969930297422576746566) (lf 3408183) (lf 3408183))) (node (node (lf 972878684850651272) (lf 8264925054926368129048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172895966150788) (lf 7969624018563054534664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 8560181045397803286550) (lf 1990851) (lf 1990851)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 7084360467899201519662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8707745983091911983112) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 15972958318) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 963875879145439267) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 698136016963354636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 1044912087954685964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3547567) (lf 891820483057057840) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 783705504831881232) (lf 117110136348821) (lf 117110136348821)) (node (lf 499765) (lf 90170356400164) (lf 499765) (lf 499765)) (node (lf 761941) (lf 7231952420594004721684) (lf 761941) (lf 761941)) (lf 3195205)) (node (node (lf 19193315342) (lf 8265096191712208519192) (lf 19193315342) (lf 19193315342)) (node (lf 48933703852103) (lf 7305577260705321746440) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 118758262374436) (lf 15906676933) (lf 15906676933)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 89619861930000) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7822230220953321111580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 114358336749576) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 15570108464) (lf 1908841) (lf 1908841))) (node (node (lf 83572548509828) (lf 864785690750451747) (lf 83572548509828) (lf 83572548509828)) (node (lf 61026184060967) (lf 8265105211006091182126) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 9002983960264349253640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023639) (lf 7305793448880598712356) (lf 2023639) (lf 2023639))) (node (node (lf 44533509398541) (lf 954875276826345539) (lf 44533509398541) (lf 44533509398541)) (node (lf 7986274327) (lf 882790748645785614) (lf 7986274327) (lf 7986274327)) (node (lf 48934106603593) (lf 9530507278) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 134149009473584) (lf 3440925) (lf 3440925))) (node (node (lf 117657945956486) (lf 7822338300747308433424) (lf 117657945956486) (lf 117657945956486)) (node (lf 1441222253865271344) (lf 882806692436803640) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 1585337444088873040) (lf 134150485868566) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 878287699444989976) (lf 1409359877) (lf 1409359877)) (node (lf 7046832167) (lf 8265105201110486532124) (lf 7046832167) (lf 7046832167)) (node (lf 112713566560397) (lf 6789149491433807593480) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 127556503011396) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217674757) (lf 864786790463569966) (lf 42334217674757) (lf 42334217674757)) (node (lf 35737416622125) (lf 954868679756546112) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 9395634188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019664322756792) (lf 1098969576328527910) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5570207763) (lf 6346364587667236257808) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 828747553654112278) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 8560181040999756775438) (lf 123709622509721) (lf 123709622509721)) (node (lf 3506477) (lf 891820486949388356) (lf 3506477) (lf 3506477))) (node (node (lf 10330573028832560971784) (lf 7084324427007554584600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613893) (lf 1044949473161969744) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1044917583901753366) (lf 1892581) (lf 1892581)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 963859940656201752) (lf 13221666949) (lf 13221666949)) (node (lf 3154468875) (lf 7896071249239915102252) (lf 3154468875) (lf 3154468875)) (node (lf 7449747527) (lf 1107960283043069960) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 13959692368) (lf 16040960209) (lf 16040960209))) (node (node (lf 112711552835717) (lf 963869282075697204) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 8265105231896812109908) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 828739305840508940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 8707908129171172032550) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 7895909104260166680592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564827) (lf 16510050422) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 108861583835156) (lf 1827019) (lf 1827019)) (node (lf 3359035) (lf 936857582734803014) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 6912925767) (lf 6124958618387998687240) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 8707800033984021921814) (lf 1876069) (lf 1876069)) (lf 3178869))) (node (node (node (lf 13356032135) (lf 918823944650850332) (lf 13356032135) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 7896017207143898185774) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510223433) (lf 7674737322161552801800) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 747687701318516772) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 1008911876090232867) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447573) (lf 747682759690207244) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 675618012652552206) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 107760730013744) (lf 3326217) (lf 3326217))) (node (node (lf 7822230218758660702340) (lf 8264925050528321617936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559221) (lf 891803996086911014) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 7674728321559367811092) (lf 761885) (lf 761885)) (lf 3342661)) (node (node (lf 303139) (lf 7084324429206577840156) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 82472499068936) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 918823943845543952) (lf 1138823) (lf 1138823)) (node (lf 6912532487) (lf 7527136358968959959068) (lf 6912532487) (lf 6912532487)) (node (lf 59928551710733) (lf 134149546344456) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 16509747248) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 918828887084204067) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 7896071253637961613364) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 9076842994153359736840) (lf 16309215443) (lf 16309215443)) (node (lf 16577896665) (lf 891802894763343908) (lf 16577896665) (lf 16577896665))) (node (node (lf 10035389090457605750796) (lf 963882483530252364) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1396180759429300246) (lf 1107970730014720014) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 48934106505241) (lf 747675606690611214) (lf 48934106505241) (lf 48934106505241)) (node (lf 3359007) (lf 7969876246530466807864) (lf 3359007) (lf 3359007))) (node (node (lf 31337759301653) (lf 8265096187314162008080) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953567420) (lf 891820488761327684) (lf 12953567420) (lf 12953567420)) (node (lf 1013431976714764496) (lf 738672805482364950) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 878297595049787416) (lf 4630618117) (lf 4630618117)) (node (lf 3825606693) (lf 7822203208151649861676) (lf 3825606693) (lf 3825606693)) (node (lf 121510062301325) (lf 8560036922513145774088) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 13154385988) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743115) (lf 1008901984982138926) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622097) (lf 7896125303430559924288) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530389) (lf 129751768203276) (lf 119311307530389) (lf 119311307530389)) (node (lf 8658002013) (lf 8560118003799113007142) (lf 8658002013) (lf 8658002013))) (node (node (lf 14161191059) (lf 684626313029550096) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 1071941933532561430) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 8560262105793049591822) (lf 14564368537) (lf 14564368537)) (node (lf 3522863) (lf 9002947964452679057476) (lf 3522863) (lf 3522863))) (node (node (lf 119307280507017) (lf 7895981166252251250712) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926681115941660810297348) (lf 1044953871208480856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7674674279463350894614) (lf 1876131) (lf 1876131)) (lf 3162467))) (node (node (node (lf 4764803079) (lf 1008889885857701912) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 963864884029227052) (lf 15772000427) (lf 15772000427)) (node (lf 5033746447) (lf 7674674271766769500168) (lf 5033746447) (lf 5033746447)) (node (lf 130857723298000) (lf 14496563288) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7527046280383705464964) (lf 105564055601216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 747682759421771784) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 882782501369053196) (lf 48934106587159) (lf 48934106587159)) (node (lf 3285391) (lf 882806686598234160) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235091) (lf 7084324422609508073488) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295240175770) (lf 828752501791981604) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 129752305074196) (lf 1663131) (lf 1663131)) (node (lf 3506491) (lf 8707908146763358076998) (lf 3506491) (lf 3506491))) (node (node (lf 10478164998020038557708) (lf 7822284261949826400280) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 126458200121538) (lf 7305550239107557474312) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315693605) (lf 8707908120375079010326) (lf 7315693605) (lf 7315693605)) (lf 3309941))) (node (node (node (lf 1677860873) (lf 954848888547205148) (lf 1677860873) (lf 1677860873)) (node (lf 130303739076749) (lf 7822284274044454305838) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 8781541966586139164680) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662517) (lf 8707610890496253411364) (lf 16443662517) (lf 16443662517))) (node (node (lf 95667176464522) (lf 112155286896675) (lf 95667176464522) (lf 95667176464522)) (node (lf 6936804533563976614036) (lf 891797947766325260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 675618018021261326) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375377) (lf 1062958370958917680) (lf 3375377) (lf 3375377))) (node (node (lf 1677910035) (lf 7822230214356251344912) (lf 1677910035) (lf 1677910035)) (node (lf 12685058205) (lf 1071947981182058534) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8707800032884510294036) (lf 14832804045) (lf 14832804045)) (lf 3375433)) (node (node (lf 1368227) (lf 7895981168451274506268) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 7305586267904576503816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 107763280150566) (lf 7986798663) (lf 7986798663)) (lf 13086818339)))) (node (node (node (node (lf 1204363) (lf 963849490866135056) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 918820090991411228) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551661581) (lf 738665108900970504) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 118759604551736) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888523) (lf 954870334929666092) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 963869282075738164) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1098953084459974664) (lf 1744981) (lf 1744981)) (node (lf 16577667257) (lf 8707908128071660404772) (lf 16577667257) (lf 16577667257))) (node (node (lf 114908697043081) (lf 963886874261880899) (lf 114908697043081) (lf 114908697043081)) (node (lf 466997) (lf 936833944576983060) (lf 466997) (lf 466997)) (node (lf 53332287234073) (lf 972855590743572494) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490079) (lf 8560181064089500958776) (lf 3490079) (lf 3490079))) (node (node (lf 48932092846103) (lf 6641530511643681980440) (lf 48932092846103) (lf 48932092846103)) (node (lf 565315) (lf 1062957274601717828) (lf 565315) (lf 565315)) (node (lf 123709823844560) (lf 738672810851074070) (lf 123709823844560) (lf 123709823844560)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 878307490654584856) (lf 9463472261) (lf 9463472261)) (node (lf 7046897701) (lf 810742495758942252) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132676) (lf 882780298319101960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 129755660517446) (lf 1958123) (lf 1958123))) (node (node (lf 112711552835723) (lf 864790088998453300) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 8265105220901695832128) (lf 4362477585) (lf 4362477585)) (node (lf 119311307415701) (lf 8560027917512914272268) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510730462) (lf 891803994274971686) (lf 16510730462) (lf 16510730462))) (node (node (lf 29139004465171) (lf 8264825971336519286800) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 12349300792) (lf 417835) (lf 417835)) (node (lf 761931) (lf 675621311187435540) (lf 761931) (lf 761931)) (node (lf 3424565) (lf 8707836088069808390212) (lf 3424565) (lf 3424565))) (node (node (lf 828746454143238280) (lf 783709902878392344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276964839618) (lf 76974940848136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892515) (lf 7969876227838769135638) (lf 1892515) (lf 1892515)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 878297595318222876) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1504246260973486094) (lf 7305793433487435923464) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1990771) (lf 15570305128) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 918839882200670272) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 891797947497889800) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 8707836057283482812428) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 1044936275599491120) (lf 3350935) (lf 3350935))) (node (node (lf 117108525703317) (lf 7895981161854204739600) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575901) (lf 1044925283906158628) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 747678905225494548) (lf 6510321741) (lf 6510321741)) (node (lf 3440961) (lf 8707908152260916215888) (lf 3440961) (lf 3440961))) (node (node (lf 990895282651873428) (lf 954846689523990552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453701) (lf 8781289765007005958152) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 963877533110681628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674252) (lf 954858784151896110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556881) (lf 7969930263337716285448) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443416757) (lf 891802890870849572) (lf 16443416757) (lf 16443416757))) (node (node (lf 9346855575561) (lf 116559171977288) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1062934733606715404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 107761669537806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277077) (lf 1107999865461932080) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 7527136352371890192400) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 108862053597232) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 101165136543766) (lf 1843423) (lf 1843423)) (lf 3490125)) (node (node (lf 3557138469) (lf 783712101901647900) (lf 3557138469) (lf 3557138469)) (node (lf 57730333810761) (lf 8707538817509052563464) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 134151559610406) (lf 15638257863) (lf 15638257863)) (lf 783715955024183312))))) (node (node (node (node (node (lf 548883) (lf 864770297789153296) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 7084360458003596869660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 101164197019656) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 13288128560) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 878297596391964716) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189349391) (lf 8265060175009817395246) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 936823497874341896) (lf 5839167571) (lf 5839167571)) (node (lf 2023667) (lf 90168543805476) (lf 2023667) (lf 2023667))) (node (node (lf 44533509398543) (lf 123151745351747) (lf 44533509398543) (lf 44533509398543)) (node (lf 7986421799) (lf 747682759824424974) (lf 7986421799) (lf 7986421799)) (node (lf 9076798001593970114710) (lf 129751902421006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424537) (lf 118755846455344) (lf 3424537) (lf 3424537))) (node (node (lf 963853893275631750) (lf 954842291477479440) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11806492703664571351088) (lf 130852286480432) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585320401323098192) (lf 127553416003606) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277139))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 7896125283639350624284) (lf 7046750245) (lf 7046750245)) (node (lf 114912724082885) (lf 9002749773083725561864) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 108864805060676) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 1008913530458210348) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 8265096207105371308084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 81373255860236) (lf 48933972254741) (lf 48933972254741)) (node (lf 135256306680024) (lf 936839987327270950) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 114358941237384) (lf 1008923970718318659) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362543157) (lf 738675561106538518) (lf 4362543157) (lf 4362543157)) (node (lf 14564384981) (lf 8560172033800502018062) (lf 14564384981) (lf 14564384981)) (node (lf 3375405) (lf 8560181070686570725444) (lf 3375405) (lf 3375405))) (node (node (lf 10330428896601853558792) (lf 8264843990133075312664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 1062958374113345606) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 891795194289455126) (lf 942147) (lf 942147)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 918841536568459288) (lf 11074117765) (lf 11074117765)) (node (lf 7046897673) (lf 864785691287486508) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898083468) (lf 1062924286098276360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 127557308317776) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552868493) (lf 954862087988478004) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717953587) (lf 7896161338824648720460) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406036) (lf 1044912086343614476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657838145) (lf 8707836071577133973542) (lf 8657838145) (lf 8657838145))) (node (node (lf 29139004465157) (lf 702640711539064848) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548443) (lf 15570526312) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 9932505108) (lf 1810635) (lf 1810635)) (node (lf 3424567) (lf 8560226107782356140102) (lf 3424567) (lf 3424567))) (node (node (lf 1286299) (lf 7084360455804573614104) (lf 1286299) (lf 1286299)) (node (lf 1630279) (lf 630578723212591112) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 9002902903167637831702) (lf 1990819) (lf 1990819)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 89620667236380) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 810743595270570030) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448841) (lf 9002893888271801679880) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 963875884313002048) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025196665124454420) (lf 698139315498287116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713690646) (lf 81373390077966) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3383707) (lf 936856480001851440) (lf 3383707) (lf 3383707))) (node (node (lf 6641530511650192507012) (lf 7527055287578597376016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 91269867372582) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7305739396888977145876) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 2342934) (lf 8265105198911463276568) (lf 2342934) (lf 2342934)) (node (lf 57729796874311) (lf 7674512142180183867400) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 79169669586960) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7896017197248293535772) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 118756383326216) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 15838576688) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 864790089333997620) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 9076770936559321677832) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 7969876235535350530084) (lf 16577880279) (lf 16577880279))) (node (node (lf 44533509398537) (lf 954875284275494988) (lf 44533509398537) (lf 44533509398537)) (node (lf 1396146674166186006) (lf 936833944174329870) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 48934106603545) (lf 738668407435853838) (lf 48934106603545) (lf 48934106603545)) (node (lf 3473693) (lf 135248521117744) (lf 3473693) (lf 3473693))) (node (node (lf 117657878806662) (lf 7896125277042280857616) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115624304824) (lf 891813891691561016) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025179345) (lf 135249997512726) (lf 123710025179345) (lf 123710025179345)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 774708756306296856) (lf 2483101701) (lf 2483101701)) (node (lf 3825524745) (lf 6641611587432091074604) (lf 3825524745) (lf 3825524745)) (node (lf 121510062301381) (lf 7231871349203642138632) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 129755526299716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 918829992434565166) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365777) (lf 963875879145504832) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 114358605185036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135255501242552) (lf 1107976775717486630) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3422740499) (lf 6420151563962208682000) (lf 3422740499) (lf 3422740499)) (node (lf 106115288703129) (lf 891797948437413910) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384921) (lf 7969930266636251168782) (lf 14564384921) (lf 14564384921)) (node (lf 3359023) (lf 7969930296323065118788) (lf 3359023) (lf 3359023))) (node (node (lf 84122774184073) (lf 774702703623634968) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 1062963871671484496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1107967979624464406) (lf 1925349) (lf 1925349)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 963853888912908312) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436399631) (lf 74775381016584) (lf 5436399631) (lf 5436399631)) (node (lf 16040927441) (lf 127557845188696) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552966797) (lf 1008905283517022260) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089970077883973778) (lf 698134917183275016) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 7305793435686459179020) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1044926381605847078) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840614172431630340) (lf 8264843985735028801552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 1269888) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 114359142055956) (lf 1826971) (lf 1826971)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803))) (node (node (lf 1279055281468375052) (lf 8264952076524132401176) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5839052807) (lf 639585917098639368) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 936831194455736342) (lf 7852597349) (lf 7852597349)) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 918820090991370268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307651620) (lf 8264952088618760306734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416017) (lf 7969885227341442498568) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 6789149506826970382372) (lf 7852433461) (lf 7852433461))) (node (node (lf 783705509597364358) (lf 1008911880586788928) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 85221546786828) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 6789077437138304417806) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 936857579513495600) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 7084360451406527102992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559213) (lf 936839992360697894) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 7674737328758622568468) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 352291) (lf 774704902646890524) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 675614714117668872) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 11006902308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 918813493921603600) (lf 1204359) (lf 1204359)) (node (lf 95668720124038) (lf 7822284264148849655836) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928820162629) (lf 135249057988616) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 107764488110136) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 11142049619144025096206) (lf 8265006135112823734324) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14430134419) (lf 9003074032256896827400) (lf 14430134419) (lf 14430134419)) (node (lf 16577896633) (lf 8560262117887677497380) (lf 16577896633) (lf 16577896633))) (node (node (lf 10035389090457605750792) (lf 1008918477656555596) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1396180759026647062) (lf 10403086356) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332287332425) (lf 7969741115451901263886) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408159) (lf 8560172056890246201400) (lf 3408159) (lf 3408159))) (node (node (lf 48929945346069) (lf 8265105194513416765456) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953567416) (lf 936856485035114564) (lf 12953567416) (lf 12953567416)) (node (lf 123709958095064) (lf 6789140491931134230550) (lf 123709958095064) (lf 123709958095064)) (lf 3539287))) (node (node (node (lf 2483200005) (lf 810737553325326360) (lf 2483200005) (lf 2483200005)) (node (lf 3288637449) (lf 7895990184446622285868) (lf 3288637449) (lf 3288637449)) (node (lf 130306960629957) (lf 8707610875103090622472) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 114362497499206) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787531) (lf 1008901980485607470) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477613) (lf 8265060184905422045248) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319301) (lf 135249326424076) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711438234930348092) (lf 828753599491670054) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 14161207443) (lf 7526956208386795044880) (lf 14161207443) (lf 14161207443)) (node (lf 105565532881048) (lf 11007123492) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272217) (lf 972855593428254734) (lf 15101272217) (lf 15101272217)) (node (lf 3326257) (lf 9076734940747651481668) (lf 3326257) (lf 3326257))) (node (node (lf 119309428007063) (lf 8264916047727113371672) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681115943859833552900) (lf 1062977065811017832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7969822184643240591382) (lf 1925351) (lf 1925351)) (lf 3195235))) (node (node (node (lf 1543626759) (lf 1008913529116033048) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 1008900880974020652) (lf 11745452171) (lf 11745452171)) (node (lf 7449698319) (lf 7969822176946659196936) (lf 7449698319) (lf 7449698319)) (node (lf 15973843152) (lf 129757942218856) (lf 15973843152) (lf 15973843152))) (node (node (lf 7527046286980976582794) (lf 105557948653632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987412517) (lf 85221278351368) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 7969885229540465754124) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293443) (lf 891813885987192880) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 774698305577123856) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 882795697320525860) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 134150351650836) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3350935) (lf 8560262142076933308496) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 7896071238244798824472) (lf 103914386137229) (lf 103914386137229)) (node (lf 117661100425350) (lf 7674485120582419595272) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564549) (lf 1071939183277096982) (lf 7852564549) (lf 7852564549)) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 954870333855924252) (lf 40133852274697) (lf 40133852274697)) (node (lf 846771849111306380) (lf 7896071250339426730030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395921) (lf 9002902895471056437256) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706483601589) (lf 9002758795676143108132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95667176464518) (lf 112161125400648) (lf 95667176464518) (lf 95667176464518)) (node (lf 9002857885867424759972) (lf 936833944040112140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 1098987168514752560) (lf 3408145) (lf 3408145))) (node (node (lf 1677910023) (lf 7896017190651223769104) (lf 1677910023) (lf 1677910023)) (node (lf 12684992669) (lf 1098969578946330662) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 90170020102166) (lf 14832803997) (lf 14832803997)) (lf 3375437)) (node (node (lf 1400995) (lf 8264916049926136627228) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 7674521149379438624776) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663)) (lf 734170311808974864)))) (node (node (node (node (lf 1335435) (lf 963859940119330832) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 954848888547246108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 6789140484234552836104) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469458493610) (lf 127555697705016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 42333143932939) (lf 963877534184423468) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458745999) (lf 1008905279020531764) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610195) (lf 78074720927756) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443580633) (lf 1044925282094219300) (lf 16443580633) (lf 16443580633))) (node (node (lf 79724123619464) (lf 963886881576763476) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 972862741596012564) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210438565912) (lf 7305739393590442262542) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522847) (lf 7969930289725995352120) (lf 3522847) (lf 3522847))) (node (node (lf 31337759285257) (lf 7084252369413516525592) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 1071964473856475204) (lf 581699) (lf 581699)) (node (lf 827459) (lf 747680004737122326) (lf 827459) (lf 827459)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 89620398800920) (lf 10000343173) (lf 10000343173)) (node (lf 7046733833) (lf 7527082324569524437036) (lf 7046733833) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 891787497708060680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 134153707094086) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 98966985834548) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 954875276826345544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134705007206597) (lf 8707601870102859120652) (lf 134705007206597) (lf 134705007206597)) (node (lf 16510730430) (lf 7969930279830390702118) (lf 16510730430) (lf 16510730430))) (node (node (lf 46731190509587) (lf 6346382602065745772560) (lf 46731190509587) (lf 46731190509587)) (node (lf 172627352502314) (lf 13154607172) (lf 172627352502314) (lf 172627352502314)) (node (lf 680011) (lf 6789077440436839301140) (lf 680011) (lf 680011)) (node (lf 3506485) (lf 972885280242204740) (lf 3506485) (lf 3506485))) (node (node (lf 972861642219094152) (lf 7527055291976643887128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 954875284410613892) (lf 6789032397843495747592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990891) (lf 8560172038198548529174) (lf 1990891) (lf 1990891)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 810737553593761820) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 7896161321232462676012) (lf 59926672416811) (lf 59926672416811)) (node (lf 1504262754050588686) (lf 7674728314962298044424) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 918841539252813888) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 936833943771676680) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 972854493916626956) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 1098979471933243440) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 8264916043329066860560) (lf 117108257235077) (lf 117108257235077)) (node (lf 532541) (lf 1062939682415673380) (lf 532541) (lf 532541)) (node (lf 794717) (lf 6789149498030877360148) (lf 794717) (lf 794717)) (node (lf 3506497) (lf 9076843033735778336848) (lf 3506497) (lf 3506497))) (node (node (lf 990895282651873420) (lf 1008889885857742872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964805) (lf 9076437670186895654920) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 107763145932836) (lf 15638241477) (lf 15638241477)) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 1008895937198424092) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709974640019669132) (lf 963865983540854830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 8560226073697495678984) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 972867685371478052) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175854093) (lf 116553870278723) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 1071941932861472780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 108861181181966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293461) (lf 114357799878704) (lf 3293461) (lf 3293461))) (node (node (lf 712727) (lf 7822284257551779889168) (lf 712727) (lf 712727)) (node (lf 1564847) (lf 114359611818032) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 107762206408726) (lf 1827031) (lf 1827031)) (lf 3359055)) (node (node (lf 88255274414894044026257412) (lf 7527055294175667142684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 675614719486377992) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 135251071254566) (lf 15638257831) (lf 15638257831)) (lf 783705504496336912))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 810733699665920028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 630859) (lf 107761266884616) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 13959299120) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572078723204) (lf 810742501865848876) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060971) (lf 7896161322331974303790) (lf 61026184060971) (lf 61026184060971)) (node (lf 7718232147) (lf 8560262102494514708488) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 8560118002699601379364) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175837705) (lf 123158389325896) (lf 26939175837705) (lf 26939175837705)) (node (lf 7986421783) (lf 85221681004558) (lf 7986421783) (lf 7986421783)) (node (lf 1777753) (lf 130851414065166) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 1099005860212703280) (lf 3375389) (lf 3375389))) (node (node (lf 117657945956498) (lf 963849490866438160) (lf 117657945956498) (lf 117657945956498)) (node (lf 1441222253865304120) (lf 134150821412912) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1585337444088905816) (lf 129752439291926) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3342675))) (node (node (node (lf 1089541) (lf 734172511369134104) (lf 1089541) (lf 1089541)) (node (lf 3825606695) (lf 8265060165114212745244) (lf 3825606695) (lf 3825606695)) (node (lf 114912724082829) (lf 738665114269679624) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 114362363281476) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740957888517) (lf 810743593928343587) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 8265105214304626065460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 90169349013516) (lf 64327403610133) (lf 64327403610133)) (node (lf 135256306679992) (lf 972868784883105830) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 114358941221000) (lf 1008923977362178134) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953542169) (lf 747682760361295894) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 7674737325460087685134) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391789) (lf 8707755023276515573828) (lf 3391789) (lf 3391789))) (node (node (lf 10330573028832560988180) (lf 6420241640352802766872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 1071965573368102982) (lf 1663171) (lf 1663171)) (node (lf 548899) (lf 936831191234248726) (lf 548899) (lf 548899)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 954852741401444376) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 5436432455) (lf 1071931485487235080) (lf 5436432455) (lf 5436432455)) (node (lf 16040911023) (lf 129756331606096) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 954862082686738484) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 8265096220299510841420) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 7674674273965792755724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 8781623047872106397734) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 7526974222785304559632) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564851) (lf 15838961772) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 101165002326036) (lf 1810587) (lf 1810587)) (node (lf 3473719) (lf 8707800060372300988486) (lf 3473719) (lf 3473719))) (node (node (lf 1269907) (lf 810731500642664472) (lf 1269907) (lf 1269907)) (node (lf 5839069255) (lf 5534662808028219293704) (lf 5839069255) (lf 5839069255)) (node (lf 1597603) (lf 891795198181949462) (lf 1597603) (lf 1597603)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 85766739353628) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 7527082325669036064814) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223437) (lf 9076680864566774104072) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 16375611508) (lf 16577880243) (lf 16577880243))) (node (node (lf 385039) (lf 963875879145463872) (lf 385039) (lf 385039)) (node (lf 93091568025198314593222676) (lf 10403020812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419007622332438) (lf 82472901722126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 972885277557686320) (lf 3178761) (lf 3178761))) (node (node (lf 7822122132367603810436) (lf 7822203192758487072784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499757) (lf 828753601303609382) (lf 499757) (lf 499757)) (node (lf 761933) (lf 7674674278363839266836) (lf 761933) (lf 761933)) (lf 3260741)) (node (node (lf 2342926) (lf 6420241642551826022428) (lf 2342926) (lf 2342926)) (node (lf 44535120453641) (lf 8559955857719852957704) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 107212047974416) (lf 1335429) (lf 1335429)) (node (lf 385063) (lf 8264952078723155656732) (lf 385063) (lf 385063)) (node (lf 1053954476615417994) (lf 127552476479496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908967) (lf 15972810800) (lf 1908967) (lf 1908967))) (node (node (lf 5033271307) (lf 864785690951942188) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 7527136372163099492404) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 972852294893371400) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 882795695508586532) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244958226898321416) (lf 963882476215304227) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1396180759429398566) (lf 1044920335231418382) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 53332287348809) (lf 6789140487533087719438) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 7305793459875714990136) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 8265060158517142978576) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 936849887965347896) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709890961617) (lf 10067378198) (lf 123709890961617) (lf 123709890961617)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 878296495538143256) (lf 4630585349) (lf 4630585349)) (node (lf 7046897703) (lf 7084333445201925619756) (lf 7046897703) (lf 7046897703)) (node (lf 130306155323589) (lf 7674593206973476683784) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 134153572876356) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 954858784151855150) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 1008911876090298432) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726246480931749908) (lf 118756651761676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134155989614776) (lf 91268055433254) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 936833944711200790) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 8560226076996030562318) (lf 15101272277) (lf 15101272277)) (node (lf 3457327) (lf 8560226106682844512324) (lf 3457327) (lf 3457327))) (node (node (lf 119307280507029) (lf 7527046284777389129752) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926090784102505085681668) (lf 1071971070926241872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 82471962411030) (lf 1990885) (lf 1990885)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 918828887084433452) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 7231952413996934955016) (lf 7449747471) (lf 7449747471)) (node (lf 15906709713) (lf 129756868477016) (lf 15906709713) (lf 15906709713))) (node (node (lf 6346382602072256233604) (lf 1008905279020490804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 10402988040) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 7969876222341210996748) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 1071947979370119206) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657363) (lf 6420241635954756255760) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466523) (lf 747687708499165220) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 118757188632596) (lf 1728715) (lf 1728715)) (node (lf 3440955) (lf 8707836089169320017990) (lf 3440955) (lf 3440955))) (node (node (lf 1279072875734867988) (lf 864774696171208728) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 98531217821732469624815622) (lf 6789041405042750504968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8707836062781040951318) (lf 7852630117) (lf 7852630117)) (lf 3228021))) (node (node (node (lf 1122313) (lf 918841536836894748) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 864786790799114286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 8560181037701221892104) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 7969741127546529169444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79174434898054) (lf 1008911876090257472) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 828747552983023628) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 7305586271203111387150) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 972886377069330480) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957885309060) (lf 810727102596153360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953559197) (lf 1044926383417786406) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 8560181044298291658772) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 417827) (lf 7527046286976412385308) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 6789077433839769534472) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 11140464678) (lf 7986864231) (lf 7986864231)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 918841536031588368) (lf 1335431) (lf 1335431)) (node (lf 126455515504802) (lf 7896071240443822080028) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 9127854088) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 108863999754296) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842871013457958) (lf 918833285130944564) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16309182611) (lf 1062924287440945160) (lf 16309182611) (lf 16309182611)) (node (lf 16577798361) (lf 8781623046772594769956) (lf 16577798361) (lf 16577798361))) (node (node (lf 79724190736521) (lf 1008918473160097859) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 747682760227078164) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 747675612059320334) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440927) (lf 882806690624864312) (lf 3440927) (lf 3440927))) (node (node (lf 31337759301641) (lf 6346382606463792283672) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953551032) (lf 972885282054144068) (lf 12953551032) (lf 12953551032)) (node (lf 123709958095056) (lf 7969732112650693017622) (lf 123709958095056) (lf 123709958095056)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 864780748853870616) (lf 4630683653) (lf 4630683653)) (node (lf 7046832165) (lf 8264925065921484406828) (lf 7046832165) (lf 7046832165)) (node (lf 121509793800333) (lf 747672313524437000) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 1008913530592428078) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288702993) (lf 7896161332227578953792) (lf 3288702993) (lf 3288702993)) (node (lf 117112149942421) (lf 9396289548) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711438234393477180) (lf 7969876236634862157862) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 7748434236364146507923) (lf 7822104113566684741648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 11141341222) (lf 499763) (lf 499763)) (node (lf 1008925627905638552) (lf 82473304375316) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375413) (lf 936856483223175236) (lf 3375413) (lf 3375413))) (node (node (lf 101715094446217) (lf 6641611576436974796824) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377247941) (lf 1071984265065775208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 7305793441184017317910) (lf 1990887) (lf 1990887)) (lf 3260771))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 7822338316140471222316) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 8560117987306438590472) (lf 7449665551) (lf 7449665551)) (node (lf 15973810384) (lf 134155988795496) (lf 15973810384) (lf 15973810384))) (node (node (lf 7527046286980775231620) (lf 107215269199936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412501) (lf 828747552714588168) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 7969930265536739541004) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 936849882931986480) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657349) (lf 7527046280379342618640) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575925) (lf 891802896575283236) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 135249863294996) (lf 1810525) (lf 1810525)) (node (lf 3375425) (lf 8707836094666878156880) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 8265006119719660945432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 126457193447558) (lf 7969633025762309292040) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517)) (lf 3162487))) (node (node (node (lf 4899086345) (lf 963859940924637212) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674276) (lf 8265006131814288850990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 9076689871766028861448) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 747687706687225892) (lf 16443547861) (lf 16443547861))) (node (node (lf 95667109314694) (lf 112155286896707) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 972862741059141644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (node (lf 3457297) (lf 108860241657904) (lf 3457297) (lf 3457297))) (node (node (lf 204823) (lf 8264952072126085890064) (lf 204823) (lf 204823)) (node (lf 864795044384964764) (lf 101165472088112) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832738461) (lf 91269531746326) (lf 14832738461) (lf 14832738461)) (lf 3391821)) (node (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 7969669054559328321544) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463)) (lf 734172510832263184)))) (node (node (node (node (lf 1597579) (lf 963849490866397200) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 963856087936204828) (lf 3288653861) (lf 3288653861)) (node (lf 100344237589254090412032012) (lf 7969732104954111623176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 129754720993336) (lf 1941613) (lf 1941613))) (node (node (lf 42334217674763) (lf 1008900880973791267) (lf 42334217674763) (lf 42334217674763)) (node (lf 855780147877691534) (lf 7822338320538517733428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 7231763265011608305676) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580601) (lf 1098968477622763556) (lf 16443580601) (lf 16443580601))) (node (node (lf 936828446616682632) (lf 1008922875703066708) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 532537) (lf 1044920335634071572) (lf 532537) (lf 532537)) (node (lf 12691760790363645214744) (lf 7305793436785970806798) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195173) (lf 8560226100085774745656) (lf 3195173) (lf 3195173))) (node (node (lf 48929945329673) (lf 702645109585575960) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 936857584546742342) (lf 614467) (lf 614467)) (node (lf 942183) (lf 6789149499130388987926) (lf 942183) (lf 942183)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 107212584845336) (lf 11074084997) (lf 11074084997)) (node (lf 3825606665) (lf 7822230229749414133804) (lf 3825606665) (lf 3825606665)) (node (lf 8707800064226900869260) (lf 936823494652854280) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 135253218738246) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743109) (lf 98960878886964) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1008918473160097864) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 747674507178983436) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510599358) (lf 8707800042780114944038) (lf 16510599358) (lf 16510599358))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 13288824902) (lf 1564861) (lf 1564861)) (node (lf 190221686292554) (lf 7674521155976508391444) (lf 190221686292554) (lf 190221686292554)) (node (lf 3522869) (lf 8707908145663846449220) (lf 3522869) (lf 3522869))) (node (node (lf 972878684850667668) (lf 7822203197156533583896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1026932878448541828) (lf 7231754255613330292744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 882787998927192086) (lf 1925315) (lf 1925315)) (lf 3260781))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 8265096202707324796972) (lf 59926403964965) (lf 59926403964965)) (node (lf 1504262754050555918) (lf 7969876220142187741192) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679251) (lf 135255768875116) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 954868679756505152) (lf 3154255887) (lf 3154255887)) (node (lf 93089501971846011145191444) (lf 1044920334828765192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419557713788998) (lf 8707908114877520871436) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3482023) (lf 1107986671322202160) (lf 3482023) (lf 3482023))) (node (node (lf 117110136316053) (lf 6641611572038928285712) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 1071946881670430756) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 972858889278455828) (lf 6510321693) (lf 6510321693)) (node (lf 3522881) (lf 8707908156658962727000) (lf 3522881) (lf 3522881))) (node (node (lf 8117414155484147122316) (lf 7896125281440327368728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 81372987424776) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 108862657576996) (lf 15638241445) (lf 15638241445)) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 1008892084880957468) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 1008901980485648430) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206673) (lf 8707800026287440527368) (lf 15101206673) (lf 15101206673)) (node (lf 1103514964915290292) (lf 1044925280483147812) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361898509) (lf 116561319460936) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623079) (lf 1098963530625744908) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061571222) (lf 114358739402766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326229) (lf 1044953867785797680) (lf 3326229) (lf 3326229))) (node (node (lf 118207768879251) (lf 7896071233846752313360) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581121) (lf 118757658394672) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297)) (lf 3408207)) (node (node (lf 99517413499013) (lf 7822203199355556839452) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 90169080578056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 11141120038) (lf 16577847527) (lf 16577847527)) (lf 878297594512916496))))))
set_option maxRecDepth 524288 in
private def p28412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6636c8006a093071482450678c020f4a6a7c5231a9d40a61d29028a04307c48104135875204d230dc3a70c351b361d186cc87ab01a41ea4fe387463f8a7b5c1c51ed504de0e38136842f07cc10b440f874e103a0ebc1c503ad07660e281d883bf07140ef420b83e2082a104c1f1041108160f88204840f07c4103421583e608521dec3a307790f0e1d183c2859b07dc166449987521262101c1f104051ece1b487b2877f0e8c1df43bb87460eea832c06720793ef60358fbc9fb30e8c7ec506388620efa10cc0250b7208627d8c48d09f509fe2ba816a84f309e41a1827e8a4304e40df45038a063ec429050618c023f3221bc5e3086d1c3e387833d0f5e1d4a82fc05d043707cc301821aa0bb150c27d4fe58afa3f9282dc1f30c0e085a7e5c1f31f951f6630287d8a0b33e541c143cf873a0f3a25fc06b1f7d12de25f84b687670e6c1d9421d80ce08721e7c4d7079d415e0328fc0a0a306dc828504789ee411a259c4b30aa941562b984c4a0a717ec1ebc3a500be0f5a21cc2670ba2106c21c5051807a021a81fc5dd207d413e2bd8596a07f12ec81f474b8fe21d2c19e504d86f60e4a825c129032a129401b814c899706b404344c7898e150c26543c187460f02824c57503b110de1d184368873184c3134437808e10e41df442b886e10ac2aa504789e61552822c6850b911f5e3ef87d6a07f0e8c81f50438e121c523b6c25706a51d8e3b68762a08300bc281503f80960f0281ec5fd0df940ee1ce85f309aa0f3a81cc4bb02cd40de2a5843a8a070e6c2ea84a30765140628085490a0540d60358712a067123427f46638cc6179c2e450318be613741e7502f8366016c043502d801a00240c1502b801206121e9c3a507a540a603283d685fb1a2c0c342f985fa0d0417c4d4f8ada15e42c947e182b615d426247d989de0f4a3dac5a90d061ed43f087d883470d741b38a388317062c6a3819f1c35062e0ce81a31a9d061e0c58015030d399e7338ded05ba3562813cbdf18260b745ff502583e2011410147298f921ca2811c249053140862f5820a896f12dc2aa501f8126033a80ec12f02d508760f986070439166e1a18349072516662cd85410b311d163ee8744a03715d47b341dd838a077280cc09301a1405e0e481c501a1405624786688f9b1f843e65013812603ba808c1f504a20092807c37907191f4600b85c889d71f1c3e84135826a13ac24c476d8fc21ba2373c76d0fbe1b9a806c015003603ba805c7e90f171f743c55009874601041e0500786b60e1a1d8c39b0761401680290071bee087c6f25007846e08ac6eb50059bb2382c1128deea007016c041500182fa24e206cc0d9021603f467f40d9993a041465640d581aa002c06c447588ea044a7f9cff30b0d3ffe0bb81e49ffb039c0f34ffb86f61a1435f4ff986ce189435b4ff786ba15747fac5891fe70e247f8c7ad0f5e1d727f7c57b1fd53fb62ac85150b053fae1bd86c089c7138c1cbc6dd0e2d05be2c384a7039d05a60b4800d02dd0e560f8803f0bd20bbc104408b872e0cfc1ca40898116002404446cd80960ef2365c0070d9a1b2a30dc61b081d3fa604a842701a50f6603483d89fcf1a1435f87058a9219a227cc7dd0e090f661d284f90c0a0f627f2c37d0d853f8e2ee83ba8dfb07cc10d46d78dae1bf225ec4b5097a15527f0c57308811e6e1ae83888da71b4c3cd851e87ab0e941ea4fdf874607c402680249fbb12342aa4fdb849e09d237cc7e10df11f163ef87c496232c442aa4fd98bd601341df47698f4e1da238fc7e10e3d0f5627883d48e4317ec7e6413182620d4a36dc6db0e411bfe36d86fe812f072404b4fd78f8e1e6a7eac3a507a93f361d283d68e270e947e646e38e3a162437187b082c305843894fd388b63f4636f87189f9f181c3614fcd8c120f5a7e5c60704353f260f9821c9f8f04bc0c14f6b8ae23daa7e2c37503b505863f887a882bb05840aa802482a7054c0ae80249f87093c15241db8aea076a7e0c3a507b13efe1d2860907b13ed60e28fb49f7b07cc304821c9f770dbc1c947658eca1bbe3ed86ee9f6707147d9477d8fe21df27dcc14d0ece1bee3e386fa8e7f1b8c39f4fb78fc21d8a3c7c7f10f1d1e0638487aa8dbf1b7c3c047278fce1c9a3c9c7e50f551b7636e87929f6b15dc7d9c36f03b93ec63b187e10f313db62bb8f6c9f5f1cec3ee870a9f5b07240774fab8e761f743f44fa9849e0a827d3c6e10fd93e960398c029f470cb47b84fa1819207727cfc1f503ee0d4a7cec24f04f53e6e02c8085001603ba7cccf83070d3e5e36f86f702253e563ac87098fce1c221c2cf8307093e4e1b882748e731f9c39c4f91874e0ea42aa4f8f86ce15ac7b44f8d890a138a7c5c0cb03fe09f27c4c3a50c0201a41eb4f87849e0dc41a94f858ad6073a7c1c7e50eb13e061b981591ecd1b96372878f09c53dfe0ee81d906e605aa7bec2c106211ece2b586b481eb037c67c40f381e6004c07a475f8dc61d7a399c6e30e651b2636487b30b511cbe3e4872e8e5b1fc43964f7b825e00927bcc48d09891f963f387e49eef1d5c7bac7f10e251c6e3d7871a9ee7026413d4f7186d60e327b7c37104ed3db60e280cd1ed70dd40ee46e18dc21c3a7b4c0a103a2044c37ac7090fce1bd20edc1c502b6076a7b3c1c503b53d962af835b039d3d8e30e83510aa9) (ReplayFast.packedGroup 6 0x1b4c81d420585de08128dbc0ad03a146d6314862f0b9146ce233855b015a074487091a6a363178c2f084c0a35f1b142ae8f990d6d46b62af90fca357095415251a987460e9c21d51a78ab6454a8d2c55f2335468e237855f23361e042c4458b81c211bc0f381610b1546862a7854b09fd467e0f3919d82c2161a8c3c527230d466e1b280a103a146667978c7d07c23d128cbc54b088210f40259138a32b14a488945938af214a42c95193890a14342564e9b82b20be2739cc231d3608c4739519188fa10fa8c7c37d054f1a2c2be86be85470a9c1a482a2a31b056c824516f8d1613fa886c37322dd3fe62ad910d1ff1462e2428784a313190c8c1518782b6130a8c2c57b23070df436051818ae23e02873c24721cd45fe06181d89f470dec7d1517d8cda0b8a8bdc37922f30ccc85a517780c608528bac47b0b3145ce39d82e0a2e315f47f5516f82b2075a399c2990e66117288bc139222d45b61bc8fa2a1df0d94877866d0e221fbc8ac516b8266199424c47258e961c941365169a2c60a628b3c5e50409459636887430619458e38d8730a2c3083c14a4fab9f560b828afc4790ade413a874c56d21d145763968298a2b7030c7da51598c4a159c35c51578af616528aac5671ff1454e2038420a2a314d42ca514f8ae245362bd847f0b2d452e31891498c5617228a3c66b0f6545162979112a2870d8c33686b4a2830dd406081d7029e055c03e9011224514860b88520816702fc059513f8a6a444a059c0b3004944f62a58440a2771034220843d2273178c1e0478d8ea61fb239fc2e30e7e1e3286dcf830d6d107686d841ca26f057c26251358e8a1c5a899c5e7077d44c63018216a25f190c1be82a100c60a92892c375224944b62bd8592a257124409b512984463aa2893c7110f1944962b890d2a24703040eb827b04ea055c890c5e50411447e1b6904ca23b0da42b5861f0d6d446e1b690f2a233123427e51178cd60bda88ac20f061d444e23f8598a20715ac88151118af214ac2ca510f8666022a886c7ed0ef6160a86fc123024e09d402c90dea21718cc062827aa213039c0f451079fa21172882c60507a5440e16083630cda0524171873d0e761b843f481d30d72026430f827aa20305f41e390ff9fa607a287ec13f039d43ee2bd90eaa1f3058c7b350f7865e022a87ac5790a521652879c37907250b562b8903084e30b5413850e98af243a2878d0e1083d43be1af8561015a05240e950eb8a5e43aa876c53121d715b42ca50e98a461652873c20d054143962fe82168e671ccc3c150e38e060692870c7790e19437e01f8086a1bb18141eb50db8eaa1fb286cc5e90409435e2078554a1ab18947fc80ad0fd61de421050d381820772381c7090e05434626284c1219f012c3ef50cd8092080a865c6df08b543262ef8204a18f15c47d950c5840a080c2d580091f91430e0348fd488eb029406f82ad03ce11d4860c6f70e3142fe073892ca17b177c01f82069ef701847bd472385321cbc39150bb8af61afa85cc06520c141ae254906aa16f1b7c3c344b980c612e285ac36f07190ece3a5872504dd00ae01583f7076542ce0228206a15317ac85450a180924282858c04502410bc602485e905e20822857c79109bd42b602383bca15717ac02683c2a15301341e044ed89da13a42aa50a789761b32852c5dd0f47011c3d150a388421de43c350a18bbe427e1768208a13b01ac390509b8bf640a284cc40b0c391b9e373807aa12f1bb40575095807e40ba849c5e9041142462a084fea11f16ac7e6508d86e23e72845c0c5087d422602d81b1010d421e02e903ca10b177c10343b3894a0eca841c5eb041142061a4827aa0ff17ac1034771879e135c369c6d30ee141f601f8202a0f7017c04250798082021283bc317037d1f1e0ac8373088b15dc7b3443f887e151422244b985361f1a259c4b909650f3e02b83cea0eb161c3a887aaa0e7095c2e450718cf613023b2c5d1011a00cc13380af0eca0ec2837c7850e0d41b62b684c2a0d717541d950698082418e2ee83bea0630dbc7b34ff782fa29f27d0c05d01091f263e48e871cda08ac73c4f7f8aee07623f3ccf51ed21f9c6f04f7d89ae2b0a7b4c05f1fa93a4602f87b69d17103404b4b5796ae15526efc3431ecd1fc63008fc08fcf11346ef47df8bc60efa058c0b100491f762b881d88fb7152426247c98f9239fc1138e708f9308bc1208e6a8f8f180c7e447b98f723a441ed8e8c8f730fbc1f18e8a8df71bec00347b78bf63f020b7c55f02dd1ebe02c8fcc8f5b1b147fb47a7838a3dfa3d2c3651ed11e8e1d190628cc70e8c33147a1873a40c23cfc5771f4107f60f581fc875f0e6c1d743b587360ed23b0c3191ef91d263b087488e3b1d8438e47118ec21c423a9c7af0ea51dee3d787ac8eab1ebc3bd46d98eaa1b6239ac7550e691bae3aa86ea8dab1e9c36a46f18f4e1bc23bcc7c90ef11bde3e486f68e771f7439d47518fce1d42368c7e70da11dde3f387768f0b1fc43c247418fe21d023a7c7c70e9d09363ed824c8d8f1f7c36345a98f7216a23cec7b70b5114fe3d2853e8f0f1e8429f47858f3a14fa3a9c7a30a7d1d463cf853e89171e1c245474f8f0a122a19ec75306791d363a7833c8e471d4419e46d18e9a0cf2126c7230499001e36880068d9f1b3c00346c78d8e001a36ac6d5000d)) (q (ReplayFast.packedGroup 6 0x4fc0a4807b0ec60eba578c1c70392105c5cc8fdf0db52bbe3e1872116892bae34c84fe95d317641a785510c2e172434f86990cd12b963248026811f1f0c0478b4495c740b45984ad996e62dac22b8b04912b0a8444a4acd805200bc57846d3894a1b4a449c235047e2d4a016c02d00522ba2442c0ad129d1f0e59c8243159d16f62de86348f4304340838af48ecb08945a846e78f4206443734735838e13c40c246f183fe09d22f8c5e3093f10bc1df42bd96fe0e945bd83a316f215342a385510d3e1a645c384c1171213ec25184d512390a6e2da8634811f193c013cb39168e22141a2835104f6009c04782bd093e15442a38041007a130c2a984430536099c378841b14ae1cd458e85f120c22c6239ac4a516851bc62a88547008200f4261826715d62e5c8df8b9515c6042c5278a5712ae146403f89ae8be3154c2a383ab07ba110c527449f811e2b3a15ec34506a209ec4428027011e2b3c14d8041167a151c2a98041088600f401f826708360af420d85470aa6110c1a2834f20c2293c58c83df163e1a7417d849e857b418452782bd167e0f7c5a242bd808200fc01e869d038a27bc1a28547069e154417d84c9147a052452b429b8aa6151c5668041007e00f42218afb15d208dc57c829b0c9a2b8c34e8ae515e2151c2a88af70986129452b429b95ca2ba457883450a8e0d3c2a88aff05f613245a7408f95ce009c442808f0be20af41218b0f112a0a6c1148b6e857b090c15e8b99009a1b6e11a8b5a857b041c1f082bc8be341841218ba2893f151c2a98443038a154426485f1147a27bc52b866d02922c82047c08f00de2b4c1338885068a0d4413d8553038e151c2a881c91fbe01242ef8443047e127c10284c904522da458b8b75083612a452b45f18c9a2b8a24fc22916cd023e0478026857b106c3b2408f8bee1bf2013c885001e00441a2835104f6154c2a6834b0a8e0d3c2a88f630db60a8415e8235048608fc24f802716be2edc0478b90893f0d3c2a88ae915f22bbc047c5df0bfa3f2c5aa40278a8e154c442854d0aa23d8c1a8834b0db60a8415e8235048608fc24f8443054a009c0078011068a09ec08385f1168a023c20d909b1725023e1338957011e40d45c9408f84ce07144f785d108721f043e186f10ed21cd404783b48be317c45cc85d10872106c1f087c10ed20ec22f8c5f1073a099c30985fd15b22d4c5c585df0ba210e420d85c90f7a224c32d86c895b317f41a7855120ca3f2c56c85df16ab1724102866895b315341e285510a0a2d545928b610836137452c449f801e00441a78551009a2d6c24f8b52857b0d441a586db0542151c2a685530aa23d8c442800f00220d3c5ae82bd07562bac11b823315be2b5c24fc5fd0bba3f2c2e4869f0cd10af65ae8acd04ce0d141a8827b110a0d2c36d82a51692009c2a981c50a8e07242218ad90ba210e420d87c10f8627bc37887690e6a0ed4077808f8aca036c14080f9015e0af4047835b03ce1c543848751093e073a5aec35106961b6c1528b4916ba046432987211682112c59f4b5d83920d441a586db01de0a925a7c4a905ba28fa575caeb009a01045684aeb95b200fc5aa46db95d62cd436d8aeb15a608d411b8fc90bfa2b7a36dcae70a8e154c442804108860d141a8827b15d62d2457d80410db62d5420d8a3105162dc45a746db808208dc10f86db08362e645768b688db7087c2e9803d0c26009c0e28a3113de189c15887c312ae1b6c03f8b7103fa26bc09f8b16962303dc5884aed8bfa3f22575c5470aa607240e38fdf0886221401f834506a209ec5768acd04522bac7e485fd04862be2576c1c904ce2d7420d8a3116e203dc5764b718a9a0d2c7e78fc896bb2b641148b691f9217f41218b98910b22142a6834b0d812bee5ae91bb15f52d76131826716b92bb6576828d05122dca576c5530a9a151c2a88b0505162c4244ac1c901ed22161a2835104f6154c0e38547039222145c18aed16e22d4444a844108860e8c01281f316ca08943268b80912b2d4413481c70392225420d8b79074600942d983be96e30d141a8827b1617071c0e48b0a910b2dc41a2835104f6071c0e4888504ca099c5858ae897370f6c47c488596e20d141a8827b1736154c0e3854703922eb42218885112a2b8c5d28ad31617081c0f885b1004922560e381c9112a225c0124ae395c6106420a8af095c72bd420d8b94910b0d440e3834b03920a7c4428b0b004a2b8c44a4b0b912e2b8e0738b0b08362b8a569d1b9043e08d456951b9969e08a45684bb5976a08dc1158b4e976b2d6c10f8b6e975b0d141a8827b0392071c1d180250b662e6c2a98547077e11045d68237043e19345b74bad8392071c7ef8b34974b04647d64b71868a0d4413d8b9b038e07245b88ba5004a07c45d64ba5868a0d4413d8b9b16e22e945d6c21f16b92e962d882069737154c0e38547039207cc01283a30b62110c8de8afb1736081c5ae4b9b87462e6c1318897082e2eb45d2864d17692e961d28ba5074646e45cd51bd8a8e154c1d18443237a099444b91c1238608dc57c51c38a8e154c1d1844304ca225c8e08af1082a193457a51c18746106c20c8b95237f08dc3268b98a37b16c41d191bd04ce225c20d820716a946f61038ae8910b071c0e48885110600928ddc26515d146e61ef8890a07705e40f146d389aa) (ReplayFast.packedGroup 6 0x44e1bd837d14de25e43738aaf1ffa1c5438481130aae15c42b78712843b0d2419f863304f5044e1bd837d14de3ff438c86df0dee03cc3738aaf0af625e406f833f0b2a165c231915f1552101c22e86d30ec6044c1458cf7043a339c0be8177155a14ac4e747d18d161aa23b1c0990146077450846e78ec60dec1be8a6f12f2037c0f387190dbe1bdc38a87770afe0cfc07986e708de1d943d0c48119fd1d962bb81dc8ec70dec1be8a6f12f2037c0f387150e1215fc1a4833f1422157c8d28a4501e611bc67f84810c660da47b981d08e27284455483690df7028c0e846e781322abc4bc8a6f08de044c1568a45019a2aa42408407234e117430f86370ca91b6e1be86430d791b4e35d8637220e079a365c6892089185e19d82ff070510d6155824907060cf417fc2ff052910a621484350aa9053625382dd029906b623e8fa0825f016c09781ad0311154e6868d1304462f322a8c0091f99151e030818c893f039c4b1413d8c66034208bc0190fa101ae035892f02822502035c149028624a2014cb47022e00a437d813d005a009c0358117005204f401680270df6018c24f8243161e2e8c22b844d176e192c5d5449f822e00a437d813d005a009c0318b7b160e115c2268b850c962df209ec13d170208f45a8413d84861b6a014c029159d045e3248029159e127c08b8b85047e2e4208bc029022e00b4567849f004e151c035813d00c6115c2a8413d827a2dea2a8cb09047e2c1a24fc699093d15361988186893f127c1a5854d0bee1b0a24fc117005a009c00490850bb2082400c81f1069e15442a982ef093d154e2ec8117005a009c0048209003200a456781f106a20d2c1a785510a8e018c10b82a50c2e172433986688a8f151c2a98b648a8f08a41168b76893f19a48a4402d808a00b208bc029022e2b54568802904662b5c2a6834b057b1a6435f41178052045c2a68551057a2d444499065164a1a8c34c84ff16b22d8426c8b5916c615342a3864f1bc216441fe858115850af611c823516ee0d2c2a686c10bfa07cc57486a30579045e5698b6516a2088c56a405780961c4a016c5e504e6081a014c02d166e01740148b39004e2254365402d80522cec1138b38805315342a887a1031e06dc0dc81b1093e00b40f98fcb0dce13fc81e8fbf00522c8c59f8b43162a2cf45a580570da500b63d081b1037215342a88117005a2bac748402d893e045c1d2802d0ec9045e24f87631f5a045c01347638f421d8c0d886990c922b6224fc7a10362016402e805f0ec6127c34c8ad995c62b64572830b17512b965a4845706162c4a571cb0115c62cb23d0c7a115de016402e805f00b62c9c5948b01165a08ac5724aef8f42071c0c18b22912b09cc44a4ae59662127c571c45716651e863d080090076009a3f3c16705f51e865728ae3010e05c42a6855100b2017402f8765093e1a6428287e715de087c5b687a116092bbe5be87a1160d1d965da8b810eca2d92572cae30bca081c1398351068a437c0444ae38112046c013805d0c9e1d8a570c0db023925c64a880ad12e12b7e1a88345038a072406880d5008a09da56ec11b15b700ec042402d838e07240164acd801203da479c56b06d21ada3e1cffd0f5f3ddc1c347a1889e11345d3476396722d141158b368e27071c0e290388df71bec5b2824316dd1bee11482311701154e11f8b66893f005c00c85f715d10ebe37d814c84371a2c27d4053804e2ce457380fd020e2c0c02c8ace8053014c01483df07ea2e82029cb9317320fa45cb402980a62e8a013c027005215341a5864b0d81023e2f18041093d014e1ee8bb28053014c10d8b410052014c0f981c70392023c01f8025074a1e82047cb390052014c3d7808f03e61b9c1a8834504ea1c4c2a98547087a1d8c1d78417149e0f6c1f88ba2875f0ebc5c9408f84b2225404787c2912b00fc585408f912a40d40474895878a1d8c131844b16bd1f0e57a82631bc11ebe1a8834b00a617f40148fc9054a1ebc3d0cb41167e112c5a446cb966a08cc59d408f8aa615342a3855115e6098c5ab40539672023c0298bb50aa615342a385510e421b2a373c1c703920e8c02080248d972dac10f8b56811f023c5a0844d1605023e0298b39011e2b945da408f86a20d2c44a4053968207240e38fdf0aa6151c21e81f1005200fc012805315ce07240e381f1007e00947ef8b3d082e2e6a029c3a5167d00b60f8803f004900a61a8834b0392023c57786cb173e23cc5d78029054203dc22b8b0c8053023c3658add15de2e7c0168b390f421f0c0148053038e072411a823f1bc22e3c7ef90a120ca3f2c5ca8b1b165e2ec41f086e68ec71d8c579402d838e07240168fdf15991b2e3658aef15b623cc2258ae091e72ce401387c3011e2bbc32480288ec7112c57e46cb9672023c3e18aef00521b2c114903d16d51b2e0478b390f862bbc0148027207a112c22686490aa60d442a6834b0a8e15440e482a116210ebe2258b9c827b08fc5c640298aa6071c0e2854703922be456f8bab174600a43d083e7073a014c578876304c62d6c0f88fdf087a2e6450d88f311f2026c0128049163e04f4374807b031e0644571413d9f6e1b2c09e83ae8ec72be456f8bab17461e84578805307ce00a42a981c7038a151c0e4823516b607c47ef843d1732286c52788f9004a01240ff8b1f152e))) (q (q (ReplayFast.packedGroup 6 0xc7c19189d6a3930c8c6bd406780ce0a8a8e3d135061947165da8b1aa38715cc8db4ba38086011417c4b5997462d627eec5731fb946fe6078c01044a2ffa5accdcd16b12e8e1978ba2a37712542aa50b386b20e22835c717123313e40d34915922a24640124ba58cf615d48df45e98bd242cc1794ba381162e8c1c68b5d20d517a617985e905ed2e8e045838d149a29dc5d280e304de2abc55a8577071a2d741b981dd14ee02645d18ffc96bb2d748dd8a76a38314348a951bf82c646da8dec71b06793ed604c8fb4834b1c5c27c81a4a3770acc1568a4ca3730dac8d951b78a4a3de25d2cba50116373450c4f839f060e225d2c08b071a373453b8a4d0ad60ab455780e3174910ee2b9843a85ff1c5438c86d10e5e0bfa754c52d0d5908ee11d8ea8a26f1c4489b410f8142043a8d9c37b072130ce6158c19047630ca8d7c63f0d7918a631d8628a34f0c043a550fda1fa30146f882311c3906ee0e181bb0a5a06328c3cf95070d1c0e38181aaa25315948c34bdd97ba39fc8948c4297bb2f74118823d1cd5466e2b2835b230f05040e7429f80b2017414f516981be2e428a4c2bb056229da60dcc4d1d5e088c7424bdd983608946144bcf878642ac023827496af00440118166871b0e341be8b56973f0da437d4b5781f20e341bd8b9f14ee037c8a4820f16ae0224600917717912d5e1988b9f071a0dec53b80df16ae416c8bb8215168245245ee8bcf00ce0c1c5e3515986d23e125abcb9f21ee2d5a367c4930d0e19cc5bd424d849a1b3a1c6cb830719454e24284e29bff37fc1828e22a29301dc55751439eea07828a0c52d0a0144f61ef8c6a871b2e7c1c6832f16b329dc06f8b58a26f1fbc35c4e0f989231343588c44827b04f413a42939bde33e41498e0ea22f016c0c1502d869a09d21c6cb9f205a0dc41c68a77056238041068217168617f41228e0aa05b0dc41c68b5796ae29da801c20f18011bd68169002821f1b9c37a810ea22b129c1d750fda1fa08bc1168c0ea1fb37dc1228c00a1c70da48718f84a1f33ad461b82391ced437e898905b0d79417e152905f053d434e02e86fca183330c62080fb1a352c463188b10a1330cac42a4f8d8a1a3e32842c17706212cfe2ba8b3ea0ff159c20c86b6a0e7416c7de821500ce14025cfc2bb173d41ae18f8e00973f2e0c5cf504580e601dc4ee504186ba1ad281cc0990399408619c83828c5318a484c4fe58cf6057c17c4fdf8c6609e27e7c0e10a793efe82186fa9f5b02846554f97a0b21bea7c3c35b0df537361ae82bb1a272cb4686cf750eae2e9a5dbcbb30ead2ed63838bb39eea2cb25d8c0db05492ebe7d386e6975b150489e4bab8aae3e02396c371040219e417a43099eea1cb4184874a975301640424b6b819a2daa5d3c31f07052e8e236853d9f2e1c62273cba3078e14f42734ba588da1e925d1c46d17430f1c22d4b9f81c22e7a14ac7410e5a083c18f8294973f03e45c84b9d8cd62e6e293848d0fc10c3e2b586b685230cec148830e97331f9435b4b97838e0b1c7c34b8f8ad60da45c781ce972b3b046e683031e412e4e06f81e6972303cc67c4b8f9f4e1eca14ad11506760a525c6c1ff20312e2e33586b484fb0dc4318820104f92da65b4871497133e541c44b879eee0e225c2cf7703cd2cf62b3862516792e0e36d86890c860df41278b6497031e6c3ab8b7f9eea3ff25afc34d06860d445af4b7d82fa27925bdc2c90cd12de617a82f70092081a450c8a1114a17225bac2c90ce63f9a5b9c5670ad6289a5b8c68b1fc92dbe163802496db19e43534b3986e23e1c7cf82c90b911d561078d128e5745a47fe426f855a09241b385670c4a0294137872b0eaa2ce2184c295061207825b5c57703bd2da63848b1a96cb0a845ad82a496c739146f082251be92d8667b8cf5044a340a5afcf9f20e60d4a5aec2b3057228da5adc0630df92d6653b82b119f229dc8bb8b57841e0ac46f740d981b232ac70380ff19f12d560848caa96a30df47e14b1996320bea5a7c2530b912d2e100827896931ebc7ff4b459eee0e0a332c6650b912d0e6018def1683017410a4b3f82c6077a575c57515d52cf60528b3988d2454a137c62504dd2cde129909896671d7c1c34b318cd6131a597c375019a09ea322c64521312cb607081e696531d5c1c14b278ebe0e22592c71d0ac12bee1b98afa964305f40f24b1f82be131a58ec2bb0f352c6e2b5919a96330d3413e4b1786420e0a137c0a504dd2c4e1b98f6696230dc4100824f04ed2c3e31e86410b9105365699140806b00d40a64b0d86ba46ba585c36523652b5e2ba8ad6961312348c34b0786c243f23a7c3a10e9d122e1d0848a849b07b41264af386ca2bca373c3690dcd1cd60348734840b17a41024b058ac6450a581c3f720812c0601b906a95ff0d9c8ac4afd86ea434a57dc57521f11f661d287d88f3f07143cf4af986de076a57bc04d20fd2bd6026902095e715a48db4af18ad241648db4aef9fb210dc13a4aeb9ece0774049815c95d30da42b587090fca073c88b87b295cb158c0a08369039d2b8e2b784790b212b661ac82b907051bee2b486fa95af058c56ac67b09892b4e060910c95a3030c8c648958abe161a271c4e303c904560f390c10229224e1b981da875f023401883ae8ec705e40f24561880e158429f47138cf644da373c56b03a1) (ReplayFast.packedGroup 6 0x3de62b685231ef14a5e2b585830f261eca8f0c7ab0e121f9437388f30132478294ad15920860792949cb0720861d8a948c37d0d794a3e2fd83d2a51b039c88351ad86c2073a576c06315d93ba677483f907da3b8a322c2570c892dce2ae8b728e630d848d644978596125a1a8c3510052187c1a2827a886b1cc421a512386ea448a945ca250a12288a914c35b2451497e737925ea513317c1f88c86a50f0d9c35a528586ca0742941d15513d54a0693289030a1223fa5ccc35d173149f62968fc09fcb0cc47f252658a1e145448e421983e60862914d18703a13e9e61f82231d493dce7d391548f370abc3cd4ae995d21b9c1a68f72a18301a47e04c9d9ce2162207fd22901fe2f240838c9ca02b011c1df4ca3a1822f5e93e8bd7020e328a778d265126614444c34c21984240545e4810d19fd3ba677483e11de149fe33c927e96332c641de527f840217b2761cec3190e08ac6184c43988630ec1ef8c3ca4b7496c264527d81fa04045e1527b8a9e1514262527986ca073a93bc347067e0bd293ac159038549ce00d800d01a549a60998166985f087c11a8c2ea03307c49344b8d86e209dc5c6827a97472e8c80c52658a36499259fc373167d49c620d88f8a4df300c70582311bdd19d616486749e5b0fe4796526d9ec609d2935c35b03a149a60fa8276a4cf42a421f52658a1e24e2931cfd907761b342f382f88bb7176c2ef82f49d8708a41218ec2a4c317741e0524da49a274c2888ab6a49b145c28489d4977b157c2ad855914452c660268b1882172ef461c810b18a52bc61b282b515e12d569268b54a4bf39f47538223188116f62d785bc9cdf39bc618821f183d39be11a82291cdd49761ae8386a4b73f6417c5259877e003c2e452578b66170431a429b8b560a6a177cb2112d10bb617682eea02b30840808105181519d633a9014a4ab495415d82b114dd49564bc82af12c5494e19f86c2826f0d1c09b4f439e863d541f68c7aa4a30abc5ee524f8bc60eea619c317070d03fe08080fd177503ee61980ff01f632b28cec17d048903ee07d8c0a81ff03fc0818bba9efb017c743c03f010939c60b081e4986733fc64e81091791308667c8f7d1c0d09168ce81e4845f30841178e71044a08f4619422f984209141178c329ce330741188e6c984330847388221047230ca738ceb30446315a610ce871ce208b46104b1986e2011c0258b18a49b4934656810718154936085810d17752d567038b5518050b1e2db849882a30b1c0a88136a48b08846ec5243a48a490a177cfd905de131a6fccf751ffd2dbe7cf8b6f06a50a3614682891bf1490e9218a2f056e2582922c2bb24893e0e1ae8f8320811d960618764a4973c0466182691cf949262c4816103cd491e6d48c410322357a922c2af056a253a921c2b10552254a920c9ab22aa274291fc57515f948f68ea923ba0862c8289bc671226d48e619f86be8e4f083c6ce429785520a5a136c72704d948de13d804922410a5e1248296a4072bdc8b39025087d0c3e1b487090fca1b9c1878099240548d60bc906b0ec50a3e7ba87410e960784147830ca4670b049045231a04a43340eb522386de4132584c5751611151e9118546a45f1ac46c34b7d82ee2df2916c575098548ae063815703ad1c8e1608722a45332ac60180fb19f1489e005800901dd48962be86c0a447006c00a80ec8ccb3e443328554a4430c6c90f42cd8cce0b3290fc2c1226948562bb815724292dae1ba8b6aa43b037c08a51ff827e47fa90dcfd123ed06960d281e4a43307ec6ec51838582460a90bc1432409485606481d8a4270c64536521186ba1ada907c283061948360a19192a4171c5c3a29084a41309241af86d0965f18cc597508585820c74842520786c61ae2902c7150e720b8a7dfcfbf1659475e18c8b449f0b475c7c251db8cee476a8c1c361230647528fac68b23e9480e30f8278a3df0d848f7470f960e0b0438751cf86c204fc8e78b069f5f0d848ea8faf22f90b8616082e0892f125c33452018c6e47da7cbc2b31f2d47ae7c287b3027247aa8ffc143145147f68ea8fa7160947ee1939187160d47e67d38b9ea3ef101c234845ca30705248c151f58a4a40ca8f9c7e30e0e0d847c282d70f6547c61b68392a2e709843a5474da2e61d32652c149194940ee070903aa3df1cec3a651ed9eee2c828f5c66b236d246648c870aa3bb0da48ee51e98cd61a9a2f2c2750bca478a022c277008a479e2ef8208a3cb19c480a51d18cd647428f1c03f0411478630f843ea3bf19ac35451dd8e121f947c282db0f65476e1db85eca2fb05248be51d98bfa2d6a8ebc2dd0f6547561b085650292073a8e9c759070d474629986a8a107013484151cf8e161cec16f513582fa0c4489a81e4a39b0c6c18f8a94a3073ebc17151378cee1722849c56b06d244dc373504584f609dc02290929ec7007400780d0822f3d8c08b4f7d8206300a7b8c00902cd2dc615282a100c6404a5acc0130012034a2f4c37302b217a4886438d871a460c57d8f7116b203e4321904516e21b6c04481870a6e1a648828c0f18122fac60683e91ef947165db8382a3070cc47b8438da30637341c65183865e3dc68c18f7123890e361c68a18a38b03e48e58089208a30128c1cf711b9a2d64321838d14323e042a09182871b0e348e28a4c9ee32d641be8f70a397)) (q (ReplayFast.packedGroup 6 0x326c1ee86c91ca5332600c8011010d32ee66483a3074a38940388cbb1c560fa471483ed180e00640088e03010e334e1d181b904823852664c071198b33141ef8cbb1cb533161d28e4099770e947208ca700220f841ee8e53182e045c3518e691c4640bc1838d8e99630e941d18ca91c4a0f947154ca987b60fc471c4c9b874a0e8c71983db1c812e3e1fc913c8fe73dcc579479d894a2e7a37dc1ed03de1b4232dc36b0cb51b2665d8e4a89570e941d4821a894b028c87844898272456220ec4070839121e1d18e2688771c2c3c584aa84330dac1c94213904a0e3446840718426241c038856b090e23fc10c8c9b0f561624231843b08ce23e210cc071074638a424487ab0e121f9410c86e711e615cc93844898426225448344878426241c038856b0746121c71484890f56161a244c7090fca456425487b2890f0e8c2528e32842701c4889821311f215bc23c8ca8882719ac09c8b8e8427203c0388369039600441d1801f0822028c37d80d10e221fbc3d9866b042623fc66984a519b9084e1d183a9253901c6109841311fe12140388507196223e429a88ff107e2b943888560882714bc03843998af63e4210cc3a307521c243f291590f6604e433584c880e3084c2838cb111f215ac48385870f561c243f291590dce2bcc3d988f300620264209809d1122187c20d86230c421d442428489090e23fc29987f30732008c00c80110746007c41f8b07118219bc84687cb0432021c36480710d8d084e2838cb111f21fcc2b583990046006400883a3003e240c29489070b0e1eac38487e522b21b9c57987b311e600c404c8413013a224430f841b0c4618843a884a10cbe04ac3a788ff0f3a001c293883f160e23048468219010e01c60388213185932ee5a68cc4996315ac6588463194e2d3466289070b0e4a5c65d87ab0ae61c2447f84a922b133162c6858f1f2132ee2b583a30752161c94b87ab0cd61c248ac81390952132447f4cb18ad60e8c654856f120e47842c34ca9874e0e8c8d4843d0c3e02645d7cbaf11e5129625184a5171d329e1d18e3288770e9c1d183a90ae6130421d843d0cd6187c04c909299371f9438483a30f6645643358139094e131c47f4c9999ae37841318ef8992f01748284c8f89522c0416d8fb8983f321c60f82371881310e1b790f2986f3ba46214c27984e35fc26c8e3e984f135c26a8d8c97fb2ff46a484a31aa92ff625384a51c5d11362268d08978b14cc2634137892204da5ddc0e711652e56841867b21512d3e1b48f9911e51bbe37790548f9f06e404347cd801a40aa377c049213d000e3e587cf0d921bbc00180ae8f7f276431289ac8ee319343b8847f08f21efa3b8c77108fe11e406a8bbb0f9a11fc23c80d5195611fc23c80d5045632a23e6c47f08f2035465587cd046e329a3e6c05d1d0d1efe06a8cb08f33179c7bc477188f211fc325864d01aa1dc46718cdf198a08d411f8cbb199208143588ce08ee3090c655465b865e403a31cc36f03ad17e68df823d0462375a147c35705820e0c14787568be3050448c91288b3f18cc32a44f781c211bc92444f38eb21d7438487e50ef613ae0b787b289970dec35f442f82ee3ffc18e906a87b31dc426b859f0a3e19bc3e68798807b131c246803d0982150488c403d80b600f4265422d8a1e3d620d6c4f72209045e2fc811700121bf49548117035a010434c804d21f208b41108c26840f3a4c7a58f2b07de3d420d6c11725521a5c0d6803f040e40d431c823307b1081e08b81ad007e1a5c00492a9040e345c31c43d99e0a3bdc1ee8eea840f17e47e641ad8bf2045c004869719e613ac7e6842e822f18442fc8697035a045c34892a9040e13ac217903507b213cc75c83031b7d13ce1fb929e885f3cac1fb8f50822f1a5c2fc86910c224aa40d68207022e3d4484e83d9253d045e30883bf0d2e17e434892a9035a081c27583fd022e10bc7a58efd213a08a476041178c220f041df857325521a642f8864d084a045c11f8ef6822f18442fc91050e421a1c27984f7022d17c67a583d9213a2e52275cc79213a30dc95483d906062ff2103ccf307460f041df849b0822323c1f183eb1936321485285f10c9a2f1464b8c4d1932099c2e786130c4e1efc2758233184e07c48f38207059e0dc4337827b0cb62d3a647cc8f047e3c12679ccf3191e0f8479e4cf387ba0fac63441ad8d2e06b46798e531d330f747194e939d263cf41ed8f589d270f141f192a48c7318e474c4d17844208cc94d8ea699e717e41eb8e40835b184495483a307820efc0d68cf31d763b2485e8d1704663a4a764c47d0ae61844319844104f2102c0f886ca9d7741ec7d090791d76016c6e38303255133ce0d68cf29d27414c77b4cf38c220efc2fc92a919e6031486990bd1a2e08cc6eac2211d5d345e8298e9299e741ec7d08ebb044e3bda0d6c697255206b47828227210e3b220d6c3e3035a18441df805b20f211f472541ad8d3217e40d690d3172906b630883bf255206b4326847d1752345c1818dd508ae33ca68bcecf08ae345a955c05901054aa634c8e22a54f3c641ee8f10a54b3cdc1ee8f4aa5472e247b252a18ade455a94fcdd106063b2294ec56d09814a6e75d83dd1d713dc62a485908a07128c2814e8f802a3dc2645cc89191e1ac464546399d260f7474745ef8bde18e294cc1770489) (ReplayFast.packedGroup 6 0x1cae12480e70e5510f61d383a30aee11f4061843c84171cf4440836f0b7e16e42d880230022170c87b820b114236fc8878825018248fc0b581d6904b20942dc80190022215404080731806087c37e8c009b7f16e42df85c30b62082c450801121ee082439e8881003239d457c923f10aa36fc4124e7591a216c42e189230cfe34563368de8841743dc468873d110216fc2d880230032004400f8259041607ec6ec82b7104a456c48a86351a2a379a6dfc08100e62ffa5f0c533090d22960bb8d368e7b022c87b81cb0046004439e833302c91cf604590f711a20b04199808b062e36fc45b90f711a20d840da85b90032004439e82df1f92083c6ad8235010e2f8239ed0f711a216c4008873d0dc20824452824723dd2296452836d21ee23441b081b5207209d2452cdbf21ee16c4008820b114a22dc46885b900323f2472bc1fb1c3b0aa41078e6a9b7f43dc2d880112236022c452820b066643dc46881cb036a008c008816503f6350a470c643054906d60da885500320044483808700f20e8c47083a51812301c1ef890691c323840da8cc8964b1214592876298b315dc06181de91c331644704d1787460ea49164c599c3a06d442a8d171b7e334c62c4dbf836a0c8c42a4c598d461a741d18c591b7e313a68bcd17181d36fe25489230a4a36fa70ec1b510aa0e944708e1d19a631ba70ec1b510aa0e943518d170646314268bc1b510aa334e03c8906986f15dc8bf41b5836a443c4788cdf074a14b42998927120e248c61b81b31a2e334c66283c715ba385a669c3a31c56334c7014d17874a0e8c34e86971a3612a46be8e2509ba38c261bccdf120e14b449383a5074630dc1e38e24986f337c0da89070a66248c88788f1074a0e8c2548d170d3a331470e8381186d387670b8c0507da38720dac1b519bd37761f08c0e9a2f0e941d18c131a2e38f20dace57059e06d42d88011074614b429986a1124e241c4918d1b041212a416e8ddc9caf0cc44684dbf920e0f1c4934d1b874a0e8c6c58e2f1c7a0f7c26e8e570d2e399268bc3e11c5d30967408e75045230921c2c363070a2c1268ac625114934462338ff8921b24340a0884499c31f8c5824cdf807a121c66dd10f11ad32ce7fe87fe995718945854487840e00f42438cb30d8a241a243c487007a2302243c207007a0e8c1d489070d8a32ec2558869090e157465588ff19871eac3f28b04996732cc65d803d10d132ce19884ab004600640ac818d037d32ae940858691c300f44834891807a235a103c599040e11fc23c80270731081e01e856f11f215c443482070b620064008801f2226203c06885990c9e02140518cb30c4a224413c8209211a03c407f40278032004480b80269137071444d4207807a166423f847911f2203c4708207014602944348f6b1121081e2cc803d08fe203c10388d7057632aa470c59908f211fc008801f202e034444dc5710731081e103808a8f73038467342658af213f2103c32f0b7216c400c801104121bf4802403d807a337c8878cc8807b081c01e826511e2143c25588e884cb099466f8019002211fc042448782b648b2132c03d04ca0e943dc803d07c6121a3dcc3a31c49081e01e8207113623843dc4add8702381244ece150702380a44dc89d1135238666f801920a200448448085007a0e941d1869f0d3211fc263850119c122761fa83dd074a38e244dc3a5074638ac1f48e248f731ee401e83a51c820e8c74c48978ae216523dcc03d074a1ee470b83a307ba38523dcc38107461ee41ee8e028f730e947024207807a081c132c3a507ba0fbc71a4207874a0e8c103803d0f720994008801919be00f41d283a32112414434f86990a02131c2cc8ce084cb09941c08ee307c63b923dcc3a507461ee479283fb1e451ee61f483e31e5d09961d283a3254e0f8c787426391ba0eb4470403d84ca16c4008803d0412006466f80870f720cc41318085112e046432690871136089c70d489b9d8e115c68a48978022006466f8087007a098c2d882090b720cc444b83db1e3a1bf41138ebc912f16e400c83a31e261bf41138eb68f730e8c714826507be3932132c3a51c6d098e1d283a304c61ee477742638022006466f8085074a0e8c77782630232193468d84571e0500f61d28e37074600f413287b99dfe0f7c7734265807a0e8c13282630022006466f808507462b74327847d04f2330c7738dbf1e01099601e801919be099456e864f249509961d182639df20f6c773403d807a0994327826284cb0e8c72683df1c5100f61d1803d1a2e393201ec03d0c9a098e00c85b9074a0e8c13183db0f72087c13242638b7200646f0821f0dfa3af201eccdf0032195456e82790b720e8c68b8e870022006466f8085023211f4131821f007a099637e8eb684c73a5c22b8d10807b087c119803d04ca098c66d403d8b72006466f83a50746225c1e383ad113a226c01e86fd0d3e3ac2743c0110032337c04283a30ca63ce474a8f5f15ba11f4132827919b236fe20d88969a2f0f7c11b8e8c99e715f42aa4ce1a4ca249c2858922895715f42554cdf8746337c67083eb19c70f746034ce199be33841d283a307ee3892670c3a51811337e1d283a319bb38a471b83e11819329e2258e609937326c65d8ca70ae221a2653ccbb1936329c1cc4cd78ade46a2653c1c510d1326e65383a51c82)))) (q (q (q (ReplayFast.packedGroup 6 0x11bc2c443a9864e20ba1d3c48d0a461302058c011017a02c21d2cd7b180a06446a343a3a49a2ae455d850d13ad09ce71684a91cb9081e9378207181e08a46fb4207848608ac6004011802209ca0d5c5411f0101c615c90b280232474008403d86ae0c9c1c3401184e601c401e80110b8e16fc2dc85b1074e15ec36086bb0696199434b858f104101c600880710356081c294852f0a0e20fc48188ff090a05e42718681073315ec35d428d81b60a34149432d818209d2139c0710355098e03982b7022908ee3e4823b046608dc10f8eb2847720ac110823a83130cb474d40ed86f61af2013c1b903621402011ce410896398a00fc3e507fe316a00ccde1185e3e9a008c0710356226c0088071035611e466b856f0c3e00a41cc4011802201c40d5820708fe163c2c680271f210046008911f002216fc2d8863500e206ac10386590d46022a008c0710356004400f801911ba218c01180d1100e028c1d4847311ad008e00c88dd0046119446b402380e206ac23f8207074a0e8c294852f04c5006607680710356081c29a87ff102e01c40d586c9040e14a429780230032326a011cb57074a21bc48988f9121a0f1c6a540198032008c03881ab040e14a40c48ae7003216e4321807103563f24103852f0a5210545a28be10c9209cc8024be19c1a0e0470f4b45874a1a8c654890311fe2c9441f4ae7803216e4321807103563f2410383a315ce35f46f9869b061638c2573c3a310b7227471948459cda39e41148c1c90573a841128eda8fff01c40d5864308fe0064008801f01ae1ffa364c071035611fc1038011003e1b2440b80d71c0e0e0470c882b1c8e19241398e45046e3782415c0710356081c30f86a30cb1205e03881ab0c8611fc00c801f0fff03dc09140ed80e206ac31b8011003e034407683a90c8620ac40b87ff1966101c946482b80e206ac00f80190c8603c410386370046216c29a8183108a05dc415485b8146216c407c0e724363ff2076c80f08c6007c00880d100322b9c32180ed010603ea573c0710356247629a8206901f205c232880e8753081c656858f0b1a2b9c7c8426384c60ea4791426384c6235a474cb450ec523867428e9d045639da43dc57f090121d604c812290d30d9413381d0909f157c45b482f8f5e1d8a410ccb1074a0e8c7138e3507be3912381c53909c5162e36284f687530ea4474443d86f645e21d4c3c711ad06161f68c5c80e301c40c2843d0752208423780e103ce3dd43d4858b0a0e14cc2c285591239162e01e89028753061403883a90b160e941e387028b17337c283880f0d8a162a381c6c51c8106160388703003e00640778d1b004606140be882b874a35fc673845701c2039c6c486430ffd1c0e038801f003203bc68d8023030a213c41080e109b705dc67344ab888e1d42105d12902821c0a038c3a9041601c468d84ab07521b1465d44ab8032008c0c483a510d221ec41583c70d8a05ec6e3407184160ea42558533007a21a43628070895710f410583a90d8a12ac23e83a5197621a443d846b078e3d2a255c3a90d8a10f410583a5074632ec434887b10ea21bc1e383ad1e55082e1d4882f041610f629684aa8417082c940843d074a0e8c2ae86c5048a39047198cc511f2240c20384db20e920be68d843d105d20ce1e38458905f15741d488e108ce2f8436292490b12036c07387ab10661f943218b5122aa20ba5f0c46707521b1458fc58911e337e43d448e18aba244c422851102f21b1412248c18aba1b14820489186fa238241dcff1070d170e23385888753224458f83a911ae00f429288e9078e23a441d83a5004600640c281791afd0ea64488b1f06f63eec2e1803d0116008c00883a307520cbc350869b02ca23c22e1c8910aba0dec7dd82a7163e170c481883f17c221a4288832f116e230258fc533007a336a448cb1f221e2242664c40701ce440258fc57f163e2f846df803c97c3022c46b4b1f8afe16e42d88023003200446df803d0956235c41f928106f633241978fbb031205b410486fd1cde491a478c4c90a82132a448c89111e223a4283855d0b86249e2c289238f5224567ba8b20920f1cf47fe48f18a5a346a3aac2b101c61d523d2c55f0f4923460a1842e916f16143c0873090ab3a7c785821f1da11cf60b085848b87170c237846b101d170e2e1873d10aa10f445b846b10d122de235910f107e228639888819bf21c1a39ec73d10ab11ac46b475b82f617c239ed0f708d623022e1c46708d623e2256c32303f61cf2243cffd080e039c2339106842719ec2998b1e8417056c2998d16836b475489384ac8357082c478835d116e248c46881b510aa06ac27c875b0b860e0a0dac8a1110222dc4918487042506ae0da89070a3201e40d548d19142220445b8923041623c419290990427084c48348a1841623c41ae81b522b21c243ac8ba70b8716fc2dc85b10b86228245bc20b11e20d740da85bf0b7216c42e18be12132234444091590e121d641c188a1856a0abc4508b83116d234610588f117c2426442a81b5038a15d47c8857d124e05e466981a48427084c46881b50046006400883a3003e10f40ac8915075a35226dfc5371a370e940118019075215f434581830a0920963368d54890f0b3c10588f1036a16c42e1848717c214b448389230cfe249c3368d55035e346a39ec2c1239d) (ReplayFast.packedGroup 6 0x5c09e84a91bde338c1118333010e300a254c1f3001e005c10f8233046a30046f88333010d04f60f881f3001e005c6eb8dd9045204f45ff444583e607c46fd8e11043e37a209ed10f010d034e6fd82231825033e13987f9001e008406780d30ae240c48a2816a81a7033c09e87f90b66003c01085c503e20594222867f01a620d44168d15108d11162d9800f0ada14bc87585990a9211ec077c3bf0985034e010800f02ca16cc2e2867f107a16cc007801700f2021c1e084a8819f04f413987f90b66003c00b80210b8a034c1b7816501de14bc33f8083107a0f0425480cf00ea2092067c00f003a033c0108165106a1fd44138cdf194a211a077c021002e1fe40c18273027a003c00e80d306de033c04084450c6a03bc07f444584e6022c0f981f10af243d42a184ff0d324012069c273027a1fe42d9800f002e00842e2808301a614bc294867f02d60f0441e84a9088a431c31a80750f1620d2069c5b3001e00742cc84791ad2034c1df90c70d9222f440588f510ca0f0e1b18fbe827b09cc3fc81f3001e00840f8836d027a15c47b3816b0a5e166480c864f200904f613983c302791e2e0f9800f002e07c4413883105820c5c7d78081108e17e42b6869f0fb518d63fc88011b661fd209ec36d001e07d40f8801d027a40621e1c2730ff207cc007801703e2022c88980870d4617e2139c7f90b8216cc00780210b8a07c43c5857104e643ec33f816b1ece0dd41e18c370c6a23ec69f88410c4a20b40a18898908321040a189089a7f379c16e8e5c91f7354c6aa866d1a7e189444c43c3801e00843fc90fb02d616cc2e2867f04e623ec3fa881902863502139c78b11f61fe44009125228a221c2e085b3001e00842e2867f02d6231461b88c3078618d431282731aa51e2e3fc800f0042059487d8d5d1bca217446281410f1537966f28143027e21c26f2c0170042060c452482590021fdc40c813f104923ee2d9800f0ff2337429783c1004205ac2e2867f01f2005c041883d095201d46ae857b1bc912a60f88c0717be409c60984a9118920f6007802102d616cc2e2867f107a22f447d81431049337607c800f002e020c2e085bb0b6617142cc84791ad22374364883d11a60aec7d246c98d9233726f2c57121ea07143fc800f00421714875859702d61e9c24c8f6706ea3fa42aa4d5d8ff2357442347f99bca14d42cc87f901f2003c00b801d08f203bc04280d101fd37963fc80f9002e007429a80ef0b3207cc00781f108f202142fc864f01fe034c1ba90188bf317e48df8df7044637926fcc0e11a15376e38487e523ba3e146ed4dc7863236fa3fcc7f9227e443c40147f99b8e44fc40087f9063220026e3d13f1b8d37ce2b691569b8f1d643ab8f7510022c8440e8dc716ae1fda6e3c70923aa43a440c47f986c60e0c15782b50ff62e0c3fc4dbf861e474a6d9c81d0fee15ac9494d698b76005c7e6475b8a1a1d6a6a0c66d031e3502682c56d0a5e16423c5cd5d0042003c0b285bb002e35a442e85630cda1e2c43b85290d16060c6824d699ad222e4440919a9ad319b42d985c5093619fc6a0c0170042060c0bb8d409abb20d441388371a7b19b466b4b67984e38dc72884dd1b052d4e20390a296570d848fd422f83e607c4117483196563e7c0458837104e0d841608b530042003c6a3816503e6005c1be818310622d9c4238b77109605f4590828f0e2a1b441418d9e96ef15f48fa4b6783e6052491e8d5d1a7a212c185868b1ad12d4e18d8d47064620d2595c1c51a8e008400b818316a620d4191817716552d4e0f981f106362d9c5a9821f16ed351e007802103ee07c417a82f30cf6059a68dce1b1c46160470c4445801e0074067844501a534167e6850099c7338c68d4cf58af6462207ac2ad01e92e1632182a084d333d41348d0487172e141c54d3f918619b44844d1583f6345268dc1f303e2345e6ed8df1043e3802671c1f303e249146f74cdf904e02844164cdb8632487a66bc31923051b0e32186c299a7334c5fa8db3033a34fa669ccd317ca065c6b34cd3832606446294cc5871a262265dc013001203423d7c7af03c932ce1098fd91fc922de2af851b116d32c62b18750970f0acc5c38b92995b2dfc3834ca9965a11bc7e74c9b82f2144412246478d12191c948468f8a6a2c3a346c68f0d1a1722617c35d21b60e223c5d1930f161d8a60ec3c709c12f862bd84ca97531c243f291ea96df3dd40f24b5f8afa1aea5abc57121e92d161e38dc096734a347fe4b0f8ae2455a0dac565029206d2575c17923811e2e3c5871695cf0c1c1818eac8b7336b41828d9c81270b642dc40118126010c008491d80ca3f52081ce491a12040c60a49138ab2161a1d7d159075e1b9a486c48509c1240e2bc8fb091ff15bc23d85968fb743ac29787da91f339c42c2401180223dea46ec01124b1235e0088b6e9137004489b486f80222ce2431c01116bd20fe0088aea8d970044365482f8022452a415c011161d054e0088152904300448da415d80220572059c01101650536008814c902f004480845c980221722012c0110049201e7e685b5081d1ffe390800920c51f5e2be868b0d75000e001866e8f9304645d446c98d92338c60446c987ee0fac712468380820ef22e3c75f0b7f0c641c345b9832605f44e545b18fae1a0a271d2090eb11306070894e8897)) (q (ReplayFast.packedGroup 6 0x1f3c71048fb9c2623ec6f58903182a40f4484c2291bf9240e283804d010e177c85483310cf61aa247dce1311f6392411a8c1500821f2247dc8f51bfa384c11a8c1520a612e46538e3e91c3238471048f5843e384a470c6a31ca1237634e8e649193193c72f430386063882462c567080e14fa30dc0091fa9025604a84270c35230e0e2857d091a10ac584442d877e0f042168425096312c42aa46ef872a1bba45ec1c701660d42456d083087d22661ad8ff2912b0d6c3ab87591eea1c240f28195039d221e0b88b7690fb2b4c89147a588de1e9243bc50912190ea61ab83a890d70fc45c748638a46240a361c37d0d850e9e2b683a68c5b0d2443145df8bbe478a30bc62d166d10d63ae8434866f0cdc30b486586c23e1214ac2af0529215e9278b1890770da48be47138a661c4a346c57d0d1a1afa3c1c15b16d51cce1bd82a68a77093c597445d8a761174399878306722c9a29ec2ad0a79209e7f28af70425207641d858685b32dfc3d442d1810622ca0e0c0c51fbd059e40e816706da406430f802903ea07dc1bd835282cf104c40e81f503e2059c80c8f6f06ea070445482d10562200a168c1f104f240641ba885f03ea3dbc06288d90ad6033c476830f0f5621aa0e0c1c101e207c44134167882620744328167067e07d40f882750132187c16882af05761fea168c1f503e20cb45d780f082cf187c0fa81f102ce0cb40788baf013209d41b888270381059e30f863305a221dc1ba816685a307dc0fa8029115a21f41a9837510ad059e078835b0c3e07cc0f888f3169e1f8c3f683170dc2059c8ac81c105a20b643a582831ced21f63fd80a3175d21c618b8b3290cb187c209881d10ca02645d7885f018221c243bc61f00523e7a438c803056222a2432c61f103a07d40f8827506ea0dc442f88b9061e15ac47987ab0fda1b8458388370c6623644328803227e23b4435c8d308e21622432c56706aa0dd435b91f910bd21762b581f503e21b9c58380991f2622e2040c85d001e005c040881890bb07cc007801703e2089c119823f0102306242acb990eb1209e1ad8dc6865b0dd4196481d827a2234157841311050a4e0be8d8e851b0a341498d07051633da31ac1f30c6a207475782251e11207610f82371d9920660f981f1108a087c11a8c2a902705f428491529017475c59047f58d02336a3f3c35b25451e9615680e30f491b2618d831f117119fe0f981f1197232fc1108cc08b8b0aec15b888c8b83126486b453d9726037c29e45b3861633da2c8c35b0ad2073a0e0c1c11171104e0f981f506fa2e12126c1f703e20dc417941c18382020c07888cd063e1b141ad83870eb21d743bd824d118615cc5d488bd11920bd62878894849b0d6c0f887f31b7e221a10dc0552229070610d80f103820934462827386b60c7c2798386849b093418c835b070e0d6c0f88ddb0eb109368fe855f06b607c418b838705822d3c91487570e9609846df88988423083c108824c84371b140e0c08301e2233469e891e8107020c294821b0382020c133c0170042060c6b4850084371a2c04141c1810614ac2bc85951ad2150c10d416786e2099a041c37f04e6059c19f80830a6a1642041c2f5002e16ec7e085bb254217142e085b311ba0dfc00780170382020c66e86c9101507060108017031a0dfc139800f066207020b3c2f50042005c2bd818d06fe09cc35f816708260cc40078017038302140e0441386fe09cc2bd86bf02ce4a8417a90eb19ba206440e87f5164a204a0b3c00f004207c429a816685eb0dfc209827282cf14bc0b382f48b23351c007802103ee07c429786a10fcd104e89f857b001e00840fb81f121d6444c0b382f50d7e0cfc17d86a105e50bd634d869305f1099e0fb81f105ea104c179422f969e099c91440f181e20d74117859110fa1b143fb88268b23209c2dd80170042007423f867f0ade15ec67a81830b22215c0bb852910ee21947e080f701ce0f1c677467f88fe19fc43547f786422d2233fc67f104e005c01081830af616442a1856d10e22c948b788768cff209c297852910e22c9443b43058aba112a117c0f10fee0aec41387f7001e005c432808300ea300a078c37f01e20c14362887d0a6a09cc89f857b19ea0cc43fb8ae310ae0acc33f822f001e005c042467f8fee003c00b81f703e21a4417a8865010a0dc403b92571c1d0c16078830503e607c418f92a904750c1633f887106621a54182885c8cff0d741bf81f10cfd03c61ae837f03e203c433fcfe504e621f436281f11fca217418c87af02e205f45bb8876870b37fc734430583e607c418c866d070a3b4410f8e9e81e321c42b181f101e219ac336885d066249dc42a86a9054e141c29a8877233a21f2078c8710ac616cc00780170b8a0074182867f06622384362887d0a6a15ec67a8ae3227e1ab435d80f11ec61fdc326808501f523861ae86b50fde1d7c18f8386860b0dfc182833104e621f4362878a860b0c1442ac6c50d5214d443e430583e6211c76883051ec1211e1ae8f990d6920962ae882490830aac1c1483da3421102418c517122520b62ae8f82904b1d743bd844a8b73209441685b91b4520b61858ae71d41209676f8ae71b5920060f981f11d0a375477047f983f60aa4742478b83e607c442a40d381a6309231ac1f303e22382254cc3904463a8209ec1f3001e) (ReplayFast.packedGroup 6 0x171404080cf23023dbc1b8863324d900860f981f10702345a00bc035002e0ad41578167082608fa00bc1f303e2007411d80350042234c476841311520ac440182a9111a070446c847103ea0cb4078820f002e090c7b7864f1be900860f981f10476234c08b8384803b104c01a81f503e2007415d82b5055e220c0b387fb065a1b14168401d806a07d40f888a905620aa4401888d065a03c403d818f0472005e160856b06d207d445481f10552223400b8021003a020c38387e3235a1b9c04c827504f20cfc30f82a70d7223940c680f705ba05f40738ce881073dd43a5828503cd01ee0fa80350562200c0f882a9111a0cb407888371102217201acce300f600d434580cf0a520cc4133407b99c60c5c04180cf066201ec42588e503ef0d741c181839eee3ffa03dcce30106033c2a6831700f60d7406bd1ed070501ee2dd80171f8205f403d8da48107338c01ac03503e6005c0f8801d20a2306c20980f70aa62eec362820880f7234c1e388e4801f003c00b8087227e021201ac017004200d403d8083067e0a9c0c64083882607cc00b802103e200740c1818d0fae14b407b80830d92035c11d8d190c9a346c5dd40d7802e007407b81f303e206c45ee85530c9a0494120408383ee07c419882f280f700d400b8021019e01ec198818280f7033c01a81f3002e00840fb81f104760bcc17c824d06e61a74041807b15c615e40c6407b801e007406b807b0cfd00d60f881f3200a07cc01a86a301a71a5c2dc4035806a07cc0f880d31abe39f475382230442310413f8ed881a7351401a81f101a6364c11b869903e207cc735830b1d0508de0f88e7905e20be474082db0605034e01a80d305e207c417c823705ba0c0e067824285e307cc34885b8846f07cc75582211db9034e01a81f303e20bc418182370d3e034a11bc66b05ba07dc0f88239046e20d436282fb06e6020c4284237866208dc1214239847220da181c195033e2fb2178c03504ff003c00b8085010e1a7c89f833104860b74222424391721b14466403583e6003c00b81f11ac23a1431a880118361a7c34c86a30f163c3478282dd094e175c32e866f0faa1bfc0439089031e36bc09480348483038407387fa847f1b14459423d9ce608f47658223192108f611e8225186908e619888b8846f033c8c080828413039c45441d786ae202a09ac32515e103c6078885e820709fc0eb407b911a217c05688d880c715e42948ae280bb0b04368405b82fa339a028c1790f71013e09a8554809b07cc0f88845103212a201cc89b0aea05748db4037a262416c35d402f82520154363402b9c2600ac72c804d1c6200bc1fc8c1507be38fc02f83f500723942017c02b1cb200bc1218c14805f00ac72c802f1bd608dc709402f806e00bc6fe805d00563964026803f1c2609041ec8e211ca20e548448c97184e131c5fe8501158100e611b83d9007e37aa01bc209005f00ac72c822b1c2500ae0158dfd0b9a013c72886a3007230540278e51212a36340288d57025201347188037005e38840c98c8f11b9014601c8c15009e394484a8d8d00560c0c6fe404f805637f401c8c1520a638fc2fa85df059e00bc0268e31009e016c6c683cf0ede1be482583031aad013e01c8c150bbe00fc0158dfd010e0cc44818e12805f00e460a804d1c6200bc72883dd20a638fa017c039182a00bc6f5803f009e38fc02f85fb24fa021a027c039182a00bc6f5803f009a38c41ed8e490c9a1f2422b403980562432017c44d005700ac8438c151c2604048ec8d08805700e48438c15009a38c40178d57006e384c8ec8d09009e00ac3b586eb00f608fc1fb88e0805701444649087182a00bc6ab804d1c6217440158e510d3a399458083e1213a38fa028ce49210e018c028860880c7392460a810d1c2501468438c1520ca3634028804d1c620fcc01c802f1aae00dc03d86e91f6e2c042814039a10e30540178d57032241946c6402f8bfa00bc8698c14805f12d4724804d1c6201bc01783f320ca363402880391bd6428481e82f11c42018c73281970206175403d86e91f6e0ec420a84171cbe00b465a4039896a392411c80391c41115e22b8d08896b147c728869d1cca193c25a451f8a3e133425f9065184d147e35586ef009a38c48328d8d0dfa1d9c7eb86a30d3e394473283f70332128c28f46fd809a38c4351869f1ca22c0c73246ef992e3052281c69f1cc900e60268e3107e600e48328d8d0d4639a434f8e510b0239940cc85028d57421c304c60918290c0e85083028c13388411f8e128c07012c83142438486384a2e6c8f51bd512d672f86b11cd1113647a8dfc809b01347094209a06a37f2026c44d1cb224246f5804d0dfa180c684805904120f6612087ce8413113437e89091bd617ac8548fd904121bbc3564209921237ac854849b0c1238fc2268e591ca20fa43018d090dfa01642f5804d096a39942e686ab211208240438d8d059e063c1ec46098dfa113472c83d70c1223ea37ec6fd1829242622682371cb1180e37e8c151212017481a86029213113472c88fb845637f237ec44d04863962301c6fd1c7e180c22b444d9c26113471f9053182a4274484444d91f63424226891f1c91113647d844c923f193422bc4571cc123ee47d805900c63054486cdfd0452384a47dc8fb1ca2384c81e8dfd0d46240e1138e208f9f))) (q (q (ReplayFast.packedGroup 6 0x3ffa0c4c733083d052e57d814b0aba0e841cf878504821d5c38a8189164221320c4c51111ce00f4465414b8aba2ddc0b88266820b15741ae86c50b120e2408281e6800b07f428182f115f6056422285c90822063c2ae80052156062417c88df062e0d7436283870eba1dec2e14005859e16941cd8005000216746a48e2f02961b5c3e9866e888b140c0fe82f115f619ac22688c11f46237a178c5c908220bc43358445087a237c36285de888b10447e28af9231a02642ae83a1073e1e1c3a987790fda230422242f18b92141c2e28fc515f2056c8c68b9b098e026457a85d50aba1b1417886251cce22222e2c4110736231c21e88df0d8a38cc85586cd1ccd07f6281849b03fa17142ae83a1073e15f421e868b0ea21c5436184af9ffa22aa0fec5030a2a157436281fd0272056445f839b074219b4582900b095d07f628185c90d8a0d7428a855d03fa113622687e28bbf177c2f383ba8bbf0e6c719444d8aba0e8422641fd8936104400085a10b3a455435a8b050cd6129c5fe90ab1a8607f438f87bb0c1a3f8c6a845c98b92177c304861b1236143c47e46358c76033a30dc6c506ba157428383a1073e1d443c287590fc61a2c92e86b5062e477a304c5150a1224042e485df0d8a1574345802b06ba17d61d0839f0f0a099c3ab8307070d177e2e2857d0aba0e6c1d0839f0e66237c46d85770f8e22ec3c2868b0cda1e24257813924723d9a2e2c43d0b89172657c918d0b92236c46185d591ce143c46a45c983b60d540ad855d0a0e0e841cf86c504ce1e140b88757186606fa2e2c8e70a12237a2a9c7a90609147e23585888a07154c28182430a3e1714492873311dd17162e2922311cd17162ae83a1073a0e7c2be873323121f5c455863701ce42dc230451f8486171428f89251046172429085cd8afa090c1ce839f23121f5c45a863701ce09043bf84608b930a9c19f87648b8b147c2e240e38566038a2e2c35d048624941c6857d119e462445a83190b770acc8e245b98e3a3ffa2b2c63f0fad154e28188790aa61ccc4304553848621fc28fc55d0a3d0bc61cd839f05e24842290c2430aba159c48b4423914618943c28775084511161cd839f111e111446d451f8d8a12d2281c3a1073a12a2280c2b9176e42ca25ac3a1073e41d219bc35d10390c4619b8310888b189421143b98aba161a1c8c55d0d8a161a189c20f06250b4634d90b48487090c7f7863705a20e441d0839d073e32c43bf845885a30e442b183b905a2240423185990a0e111412142d188c6413c2b784630b32141c12182d1088b2f84340844485a30ee4232891084870e442b183b90486239c46a850b02fa0b42226c39f0f090e46121839111be14bc1c882431be6237a1c8d0fb072111161d0839d08890e468878849077223f4226839110e615ac48d817b05a10e461b78be106f62c3c34d8390896716342b89031218e07147f780950965129638a8b20877314a41dc445d9fa21162126c3a1073a0e7c070824c87731ccc2bc824308ba1ccc2bc85950ace090c46a857110c2444c40284730771117657188da87730e6c1cf879c870b102c0104303a2b215ac83742d187420e741814081810200741dc84c28487117489f845d0486129420982d111ee21b42bd90eb070a242a254c17d16420e5e1cb84e0894b11741688843082715bc8a642438396104c12185072225090e8a2857108fe164c16882430ae211fc0618c37232e23fa22ec2d108ba141c8af85350a52210c121c2431221117695082d1102a0b4447b846d04fd115e1e98fd50b5600241df4339877e0e9a168c57b23120ce422b911305a1115e19c8b0e889b113428c851312351136424850b109910ee1e9910508750b46168844d08e609fa226c7fd08ca0ec2168c80d05a2219a20ac3170a41100e1de83bb0012423a13fc0e104fd0ce629a84030a52141c2978567082a246c426833910f1111612090ae887718fc1cc44038a6a453c2bd91890ace14a42838403083f213420ac17d04cd100e12189011162207c239840301be05dc8a1877288070e6c1ce80750805104e8a788288487090c1cb876287b3186c1de43cf86b60c9c82c8b068763039c13f43858a320ce61cd83a10aca050421d919a85a311a4168430384821e4427042f18fd61de421142d187360e7c7c38569094909fe1ce839f1fa6079a133c3a1073e14fc38e81e484c30d6c7df424da1961e1a121c3a1073a05e427040e381c611bc22e8ff508960ce48ae87a884830e7c1d08750839b461c0e6423f960a1fb43bd88308473101c0f387150e321ddc37b86df083e04441f0845a846f01943db4233829e02c2112c22104663a92104c26104ba2e240e841f58d8a2e1a0f9ccc5153907c61ba81dc82cf0df47d440398072059c4cf814913b5059e09f8143143900e650389c702822a62007c00f0071057600788bc82a7003c3464011801e0042058c00f016104f60078664822f003c44d40f1801e20fa067c00f0d9502ce007882e8107003c4154081801e054a03dc00f10410136007815c806b003c0594025801e198a010c00f0b9100760078024802f08946d5400f827a07cc0f88035003a003c00b8227046639da00bc1f303e23a2410f8eb4801f005c0f981f1003a00d4010807b106e003c469804d00f2089c1198c1880f700d400e8017227e00840fa81f11006) (ReplayFast.packedGroup 6 0x29d401180df155a01d4236808917a9045607a8cf51566008c53a846902290e6e2b58b0686d703347ef4299a0420a62178c51b14f903d601180f505e2279455d836b15160e3410d8aa686d727941c68aa7064e0d742dd42f1804615742c5802301ea0bc41b58b8314950dae4ea846f01c2098a178c0230aba13dc3628a7505e2045423b8aac86a70ac453a43038a362ab2180c0df05662e42178c9d5138207d61ae81f481eb008c07a89e5071a2a9c178821b8c86086c94842f185e2447c53042f19516008c156916881eb090c07a42a1a25e3f2c15040f58046447c07a89c113660ab423a87a51952277c7da89a281eb488c079911f004641341b582f101ea2804535846f116e29f2178c9f3146a29045c990430e610b9e0bb88f885ab2e4c7ba8552822b037c03982b1022909fe29a9156812b0b548638571038a15ec7f78be1209e2c3c04a84b322d61552133c6890731008e13f896904ce25fc011897506320d5c7fe8f750eae0b6e157838285af1c5438b86d10e8a483a011c26712fe008c2bd918912d20b5c1988037041e0c7c1578ea085af24e4133897f004615ec8c48969055e063c0bb81871af10b4603d865884cf099c4b4827f99ea008a133c02317c20dec2bd828104ce0db486f820f23660cbc34a90eb12ea37ec336899084cf07f44ad424d81ce339a011c99500461b144bf824d223e256a126c99500461b144bf824303fa25a2121c37b0483190c36d83930d1208be1a18b6484371a04109d20b1ffd07f67fe81f981ce092415487190e5e4582096c52f15c501662ae81f88047008c4ca857b025a01644bf837b17c20b4444b412d92960da467a8969025a25fc0fe8f750eae0826157838883fb33d47fe8968825b447c096418986a6093c1be86430db63ea45b886670c0e02cc7ce40238aba06244b4812d049e0df432186db225e2d447d480db0c0e3f040119248832b039c685412d832a2654096897f12b633d40ea896883f345543c985c2832b04b44bf895b0aba0d640ca8ff508d6261a0cac12d12fe0ad44ad412da446252c4ad819512fe00042b58365103607544b48cf5132a07e48598f83185e3fcc3f387570eb2082444a8f750e121b440f381e50dce04b416b821a83f315ac0ea896906ca052c7ba81e703ca036c44882470e960c0411741d585562e020cac95b129606544ba91fd13221fcc4c681f912d233d48c489950a9207542b587070f521f8c8ac8587250e04e4283866b20a907e67fe87151eea47cc90441d59eea3ff44b481e701b6166c448419586d60624879896883130a040c1c0e702df03cc685414b8ad61c1c3f1886911e504162ad85c280b30d7402c897523021fdc49c405986ba15ec18c83870eb21f9458290eb13210016249802080071c1c3d487e30dce41fc2c440018312001402c855f096a01640c480050abe0e841cf800106d214fc3a982410e3a1c443f687ab03a21ecc35b8589013241fc0b7861f08c6242c5d691890305000602c8189000a157c1d0839f0ea61fb40a59147000a0da4002839f074201642af87530fda062488e800500b2157c1cf83a10a7e1c440e880990a0e49ec0c482410f56162423187530fda126c7f088f3000a01642af839f074214fc38881d1031209043d585890832000446d800500b2157c1cf83a10a7e1c440e7850704ce05c40ca8843066606fa000c189000a0e7c1d080590abe1d4c3f687b304821eac2c4853f0e22074420c81cf0ebe1c742d385a5000216842ce85a3020a0e1c00181890711052e09c814a80070b6c43480028313062400280590abe0e841cf853f0e3a075439982a706fa12ba0eac00500b2157c1cf83a10a7e1c7459088e71ffe443c42641998dbe11820c4c6c500b1060e7fe88ae82ab14cc19882131fca19ec2f586a9019e32cc31d861715ed052e00283a1073e0c0a078c35b019305f43d74059848600142b583a1073e1d4413387151ffa22d41be8243054e05f44924005873e0e84121800500b22484064892519621292064c243000a016449085630b990166002824310fe016406488530306463407888228193001412183a100b2245c2dc88c480b30164002824310fe032461b8822819309fc121800508da241202cc005048621fc281839d02b60554429814b00b203c441180e119fa060c064805f120a01d45e441838486245c2908469049903c604c8243000a21fc1cd83a1073e030c06089170a42108a02cc1d5002203c403280591afe0664604414b8486001443f857502963ecc477414b8486001443f815b10a6062448b8163119e0c9c1b181390306052c35981fd116a3ff438a8f750e721d5c173838303f20acc15588230382228a0fec24323121b6c2be868119b624920c1c243000a21fc0ad885302c6233c0c1803c8297090c2e6814b1249062600282430ace06242e689248337215401e4189800a090c2b3887f02b6214c0a5c17904cd00162ae8503000a052c43c850f10cd052e002850302961604345857d0d860ec442c414b800a052c23588668297162412087aa819302e4064801c800b140c002814b0312066c28b85110e66246a0cdc8490e6614244264189829615740c4883910920d743628509109a1a2c2fa802a8313145c46f86c50aba0e841cf878504ce1d5c0cd925c8297052c36292231072146c46a414b8aba052c0c482410e2a)) (q (ReplayFast.packedGroup 6 0x4c2077c67701dd01ce03991be85f71cf45c94201937e14544dd40b7803a02dc04b40cb84a2177a035c0cb00d6186c1b886cf0c2e15f434582a70f1618cc7b6834706920d2c38f8611040219e45b6866508960bea30dc0cb00d6186c2be91890e3e3db4362896d12c225f44a186d3995a475230dc0cb00d6185e2be91890d161b144bd896108ce1aba219c0830c2d109e7d5920681971b4c2be9189054e1f5c07080f30f3a032c2378772819718cc1a4833f0afa1934089827b1a06032c2198431084e33ec36b83df07f2186c67e805f17911e762be918901e603842bf846f0f411e4e20083f518b91b4e362806a8857146c47c42fba4fe0bec198926908551abe20380e70da51716246852520e1065604185c480d701ac36786af03291e2e2b284a5004106560ca87898f12060c4b0478981e637e23c3c0e7233d1dce07980e119fd1dbe23192488b8b093c8468b8d0ca232ec2e24195832a01ac36786af9622020c35786178c66185c328872d8c1e0082357c6cf1622020c43d849f8cae195430780b288970dc47c5427d84fa49fa0e6c6790c221aba0cac44b00d6127c0e680f3032a24fa376cf751ffa259a252c2530c5109f61dd85e710ad01a624684fb00d240ca0e6c6cf06b60dc434582a716be15941a383490c760084100867904fa1cb417d8099062e04e40e6444b8aba112c3d8875f163911de203846708b502be073924880d7127c2bf84770aba01ac4bc896d128611ac2c487ab0e124754398897d1262149c38491d512fa46b409c87e506c2219435a8ba90cd615cc26384811fb23782035c49f08ee01ac3b7876b0aba16fc12c87570eb23dd438481e503ce49ac7b28055011a051409d846708d602bc40484a50dd91dbe23589448ed711ac4b7406b893e11dc2ae85890f523dd40f287b10ebe1eac38485bf02e225041ad8f65070e04e40358317032606fc497406b8a4a14b40354767898e3f6413c475386a6162223bc4770e3f1494246857d0d162ddc37fcb5f1f1213ea276c55f0ab2285223bc46f0dfe127c29681690afe15f434582a7169a11dc35d8d59067e0d24240864b0c9a00e413b827b1cb642a421384331c6613b41ef8e408dff15f434582a70d76392c19f83490c96193482286a48dfb13fc27d818120c11be685482788def0c6453246ef955628448ea8a8c88ef05a472584771ab11bae3d587b10ebe162a374c7151eea1d5c2c546e3a3fa2a3223bc47700711b6636c86e307be3772371ce3907f2302236cce251c560fb460346d7838e46ea30dc61b01760072035c06b129224dc09f89728d973dd4361cffd12c1127e365857d0d161b0c7b680f31a1615fc240849f08d6392a36acf6d09011b2e2bf8f6d08de120472546c986322072363c46719391ace233898a8d57119c49a468d92fa2c144b646678cce2c2233fc5432121199e8998b9a8c37186c00e406d811201b2332c34904f906168cc886b030a3c8a331c817012d186e40b8e8a8bd7124c33444958036125486b45bf86ae16fa063c1810bd502de05b80c68c1b2ac45828a8e8c130c6433688468c0f083c18645f588e23fb22f5c17f0039177e05b80970a8a07c22eac6e31725173634086da8b930054004816a8b8f033c31f80ec8b8b40f415145c38abe13da2dcc0cf252116a62ac855b1589031e063801c8b4f1a1404145a58286069a2d1c55f0ab628921a9c7b104730d5c2e3402f805e443c11c8cf50b4508e611c83528b170d748ee838686a703d401183530b4a0ae42c58a608b4b0adc5254189849e0df40c44353970603d4011835305662a2c2c5c55d0b15168e07a802305760d4e011835301e9166e1b081d0862332ec80940f5805e443c1888cf5062200bc07a85a300460d7429a92a10b363efc541459b86ba166a2d1c0f5062200bc1ae868f1402166e6868ffc8623008c188859b071a2a9c2d0c35d23ae2cb22cdc3110b36008a2cec3752455110623184408b371b141ae882507110c46017910f06211186199900e888b111423044b58c860df41278b7121190c4618884b50aa71b6c32186890d0a01ec32280cf0a43184432845038aba13da25acabb0622008c5598b831496029465444b38aba16243c99154862308e407a42998e122ba211cd10f005d03d6011916914e9025604a81e10d021c647ba83990e5e1d5c31b8298812b0c840bb81e10e321c5c7ba872f0e8a1d5c188402f805e03d404a802306ba33d44e0812d8566344a08ac0e108d208e2017c115025a0252000c001005d08460008210875f00041d740078002001a257c0010db1129600086c688c300042d4444580021b521cec0010f6904b6011835d01e604b4070818714fa05dc03a8089178d04b601182b31ffe3dd43ab8b16822b33d407a4095822a275407a809508f215ec7f78be1254218fc7fd869705a1025601180951346277c1b48fbe822b0e740968114883f08dc32b412d81ea107c2228023094a15ec096846116d23ffa252c36d23662f8434d92a088c30e8452e444d9eea052a222c0f5083e11141bd8be10d02084c10c8aa0888b008c4408b9e883f03d467a841e8847158c3369206883f008c20f80f308f22f8407082fd143e05dc2368cf0883f008c5128fef19ea18dc4078a0088331a6c04543b19ffa29d21d0c177073f050494a439d81ea025408ac0f519ea03d408a847901e6) (ReplayFast.packedGroup 6 0x49a42a182f70d4644b217fc61f0c6218ac05980cf05fe42ea184c35d0c5618c430f857b04ce033c35f80b305ff0d1c2b384071ffa1c543f287510d72120c3358668822b058c67a811484df489c955419990960f4a08ac163033204544e889af137a24d415583590492037c184875710620bfc7fe411584de269c49680a5125a159c08a89ba84df20144d5826f126121961378928900b15ec42e892b01be26b423984070f9f1abc880868b005d099e31f8266886b039c5d0419982c606644e889af10ba26f21e2c0e7086906668a78199134e1f3c4cc86250e0e02b47ba9093164219ac4e084ab0a520a9c34585650c760d1c35285eb09f106668a788050af6217443289b3095614a434590f50c6e150c2038ffd01ce13ec38c83c5033121961ae8861855e34345904805900a26aa42fc4652201201642b899c82c7058c42f911b02c6217c40283630582270c1b6837b0e6646cc4f28b7d030e437c18b8b2105ae1c9a42fc16310be27844da86250ace310c4d280ad15e61c343bc8407084211944ee485f936a270c0b182db100b43dc4e642db85824824402416385b62e0c4da82db13ae2784321837d231e462435e89e50a9215043408b210ace101c66d8715139a1c243f2875115e62bfc24289a50cd6278c0b18ad70d36496a16dc9d706ba270c7fe8f750eae275c8e582da90bb3ff442cc0e70e3610d2271c3190582138c4184857995a2bca42ac31901e121462b4926a909f3cbc7aa83f718f9212e48e884a909b26744e981491389212e30090350545105e78b8ccb082e3c822d2c9b9133226dc66b89be875f0ebc05280a3132d0ebe49480ad12550a4e0c38292825304a41d744ab8d160e62217c0a910462104427884b0a2220fc0bd87630e2a1c5c7ba86dd0f5210bc4268afb0aba21442c28485095621da27cc611004110be4118841109e02a442587630e2e1d1427c871502f6144441f85a5210a10bc160868102721b6c42a83752036214242ac6c510a70d8c3688a710492291a428c6c51561213e911883f907e2104411884f0d8a284a427c83f01522104411884b0a221d8c2af8f750f52161436287d2909b1b14547484b8d8a2aca41fc37b043202a4411883f0a2215740bd884b11f211ac50d484b908e23e4424c46b152d211e18e881f903e2c1a41fc37b043220fa372c5390dc921160bd81871b1d210e2ae8c9a908302a40c381771b1d20fe51288a1154111162ae9210879b0f34504814314450f3609f8141153d0f2e1e583cd088920e6193883786ae0e0a41acf7710630d64420482390461b14173481f827e2462404c36d236510ae0bd802e85cf02a4215922305cd10ae40490f701520b9e173855b02ee10ac5564809815220241738a1711422a4a404c0a910120b9e23385110ab60b9a303c2c10c0d20262ad881f0db623c4340883108e2202240fc4670ab6207c28d8835140220545354835890e18dc07686811063084c54d482f88ce241a416cf750ec5207e483881e84db0924160835f03f6181c154826d0e8520ae336920c9053061c6c148258fda1dec08244b58c7e00820aec15d096902761e683cb01391bc634d8e5282bb0df45cb824f06e2224489780e902ba00d437888d6815f119c05748238ab6119c58f42d985b2041219dc34d06860bda16fc33b05bd20868d8862c8c0f0c8c303481f94d6213c500481b8eae052c85945a5863a169240cc35906ae254240bc353020902a68c780a881d703a4075801c895f0d743fb448b895e0b14245400386d2156c001481582ee188a14bc20f052d203e12482a90c4a0b040fd872481531ccc05446399f760d2487b863884e30d9c3128af3015a1c1c38690930e961ca4138480d85524862405c51711a1202628d8584900b1c547fe442b88e210aa31cc36f01820cb491b863886270c8c189477d8f02041222cc77d080e11641e284fb09061e12401c63116950806100851b0a2e29ea400c801014602944f34801910a24fa3fec7a902091ee623787b8816f205c05b47fb8d8a20b23f3c57122a1171e2da85c68fb7142448947d580d600ba029c0f900a508460f68210851f0c64147443586b210d2279c36909e518862b687da81531f543628621015211ac4ec8a791ffa3dd43d4871f10622af219bc55d066d1f5605487d388ce11ac5544623827e4a52310c46701531f4c36280a914e226e42ad81770e3e23e428b8a7281531f4c362855d015215f43458ffd0d5e3dd43d485850a2e1c7c55840a993a215f434586ae813b1b9c47980a9013a188431184448fa71f543f3855d0b121ea47ba8fff0aba16243d48f7503ca05c43d8875f0f561f941ae86b524ba19ac18b868b16ee15945af86a70fa618ec30886cf00411f9e2ae80ae8fab15743ea8b1f13711f562ae85890f523dd47ff89d10ab602ba3e9c9bf0c1226da3e7c9a715e626623e4c2ab21651eee0a08a908f73119c4bd47b58d9e19e401047a186c6068a275c36903a10d4601484eb06a11e763d582998fca0a62035d11f00d51e2e2be80368ee7145c1734299a23a0a6236bcfd915de09da332c63b0041186e2b983b7098517f610b91310bfa194230bc81704e9177e1bd815280a700a402984eb8c3e2b7a225c541206d09ee33f84c4808b011413d41a1832e2f7a0c5c18b17be30140d08c0c86971c547ba87090fca1ea42754131838e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa4393460f907e277a2d1cffd08d61cf2173c07f106104a687b81288533195432b81538c1e01ea094c00302a61eb417381290ab61b1405741298006054c3d682e7005e243c3be818f066221c42d18a250d8a04a452c837105321d643cd41298d8a0d6c3e4881b0eb213cc7ba870902520792438c77d15a6296436281d48efb10bc4ef42e795660b9c2ad8155156e119c7fe8f750f521df455642e785ce27523dac84113bd1eb60a984af01510c0e1b8835d0f561ec4438829882a7000c0a983030d8a0c0c2fac2af17010c0e2ae87ad02aa27540bb83030bea23e23d6cab70aba3ff47ba87a9155a11ac3bec5150b0917d62358aac86970da41a54153800617d4362849d02a614943be415386e21f5488580c51006054a3cec249055245823b9c5590ee51df62ae84af0fae18dc3b789ab1492291423587728edf0aa43954297a2c60a5a2fac0030aba127428387868aaf141c24ec6cf0d1615943eb863b0f6a008430886a4871711f445542019ffa1c5438488690e55000e10080f1117e1b1410080f1117e03c42ab85f5093a27dc1c58a67122a000a1c5c0f10bea22541c545f581e2140c4af455781e20e2c4538201031e1f5424e89f70abe0d6c44a8a6700063dd40f281e70aae1df402a455781e20e2c3ea849d13ee22545338a650a2a17d423887ab252e1c242039159094232c224ec38b0402112657e80c1029a155c08e812701b61dba1c5c0f10716298c8878200871703c451688a70402063c1ac855d071627dc40d8f7503ca079c2248a6b1142015438488a314c911260788a2d071627dc40d8f7503ca05c42248b7714d111260788a2d071627dc2798447856a42ca1c5c0f107160164533438b81e215741ac82010a06257c5688a69056a42cc3d687fb1fe60c7c3ac849d0716112465840f18402443c0784273888e21da078c201118622ec3ce88bd15a60554257827313fe2a1c18f80f084e715744608272917b15740aa82f111421f523cec37111860cc445e8ad313f205542578a730f3a29d245ec55d0faa05f40aa88bd14e5230e2ae86c502aa12bc5398a7502fa121428481e511f21c5438b87510dba111c27048bd8a12258446188c8917708040aa88bb06ba12bc45e8a8702fa0c7c3d748bd8aba22f4460c509233922f651a88bd04e709cc50048bd8f8e2a0c259847114f922ee45d815514e522ee2578a751143248c3ed44af8662159425787d70fa318ec3da44af8a5a1f42094c1e700ab015409481ce85e313dc4b34201840226dc178855d0e6629ac2888179117623e20b0c51102c10bc61008a630d8a080453184af136d05860b0903a840343dc46682010d8a26e2100c6c5117a15740bb8fff0e2a1c2410089f9252a2b9409c8a7311420bc4460420182ee157457d82011183230447c48cd919a26e446782010e3e0a4c4e048cf863e0cda466c4af0aba4a6428d8a6e919705f464e48c983c605860b0889a918f11bc4b048c381c22582460c46b14dd22fe8878a62917b26e44118a70917711ac53248b98146028451e48b7847641f487e48b58d2e479429b476b88de1daa181c5110605114e22988768b0711ac287858291671ee42c188b18a1222be2878aaa915b28342878a069093119c42448ab818a18cc93381c0888b1c243f2844485e3144417848a984a23a2a222c8690889228e3d582f48f3b1e743ed48a18cf6470a44cc55f1131226e2378584851305dc16b81e105120a148b2489588fa031431988ad0381096e59087150e121b4412d86e6911f11f40618122879f15ac1e7438580f60e12446c6430cad22262b5881b169e45cc91440818ae60202442c47d2405219e4338e790c1641f486290fc88874094221443f82fa471c0f34385887e3f841db838491031e4c440418d801a00240c64793910a1e4c427488587de0fec1fe8c60833f393c608819f1aa5220e63e8f4307d231aa440d28918f521fe02583be84a7002c56641538692094c0a9487b8002425a43cc6cd1c51207e07491aa84db05dc13646e5944e119451041a7827e069c372881e90e7409483e811c90db123467946e58dca1c02433cedb219239e229cc53909c1110e57a9167088520f6283883c90cb079c425d1632045143628685f0906b20d47fe483382fa1d82418c07d0039201691d8af283df29340568a1883db07b40f7874a875f184404142a18c860a8436d4115880e119441940d5822a447c06a41638072456206ac11502c633d440283af135e26f406a8934875f0ebc402d11301161a6c5f040d5a446035415692231f5a26821d7d223075e201437387071eea3ff4596892c900b265c432899884e3092413847cfa37a3ff208ac16319ea045217fc2bb174d0a562b684c4822b045417f89d084cf0a5413346b98c2218c432c42ff86ba26f417bcffd1eea099e3ab81ff855e2e9a08ac163022a0bdc4dc81ff1262037c2038469167218dc2bd86c10d72044a0dac66d036907fe892899d06d211fc4dc826705fe07fa17bc16305ee1f3c6e6892c8f9f1f3c159835d1a251f3e2bd90bf12661ae620384650f9d0c2631b8b3885ef058c08a912508fe099c0ff86310c5602cc18480cf073242ec324834723ca0bdc33986cf16f627042418b210b4b1c7446242f7866a47a42d241ff84ce195432c863b0c22033c01090bb068e0cfc1a491e504ee01140ff867316f6) (ReplayFast.packedGroup 6 0x1b8e16091bd1641189e11682db14dd08b6377846b045a29d22c3c0f100061bbc54643b981ca07442ae858713f21bbc50840e581ca1b2431383b90dc6157c37b86ef149d1bde0ea86e380060d9451846278d920394371855b015e189c25989e68dc727bc0ea89fc87730ee42af88c28d9307442c3c89104ae147e3218533231215242a085b90c2246c432843b98dd60412072c1d101e21e841dc851f0b0e03c438f80e50b36075442a8a528b371bdc7fb87ae81cb157c37780e48b0f000c2af80f10dde075451d451f81e21b24299871f0a3e161c2ae859a8d9327ec0ea89ec8b37143c3778a008b0f1574364451f800622b40738d34877311f437d40e58006157c1dc40318abe161c3d5870901e2222c51c8a2f0b3646b4018919f048a039443d44ed8a1e2912223c1c90fc10ee6375851e83a3074427683b9088e1b8c5398aab0ddf039c23592488dc722bc8c78ab6888f0ee40e88515088e03c43714447877214540e88a108773074427683b901e2161c3d587090fca111c5488a1514920d843d6888503f61adc4348e7c888f074437780f109da161c3d58709088e226450946ef83a213b42c387ab0e1203c443a91d514724a1404c80f108fa22140e88a3909da161c3d587090772326423586ee90eb13b42c387ab0fca03c45828a04888f1eb443a41d1888e074444688cf23fa28cc374c6e91ff9233e2af889104ae1bac2c484630bb122360788a3f031e2232461c0af000522362af80f1011a145451d41d1888e0d940e846fb9122095c2ecc643111a23542ec85b886cb0d6c37d41d1888e03c40e883650fe62a7a0e8c447031e0d940e8481b83aa000a0e8c47d06b6157c0ea800303a21adc30f88d486cb07541b2800281930c6406447c99eea230a2acc7c90005111e078844713d227c46708f750ab23ff44f3455993e215643ed918f13e515660788cc313d1111e2ae85590b12111c40d48c38eae16fa40dc46b1439111e30484468ab30d4c223c0f1141615647ba84468ab3156407887a90b0e1454503444781e23ff400184470fb6463c50644478f621d7c22343b981e2141c1dc8bbd1036230c2c387ab0e122222461c81b0772284c2838bbd0b0e1eac44cc7e5250522263d68a4910eb475451c47ad95e61eb45588149151d206e1dc881b177a141c1a985869037141c5de85870f561f940c78875113202341ad85870f561f94384881a90eb03c4504915513d10ee628380f1077213b423e85870f561c243f2887511862c1450a4875940a28e443a9284877322241a9850707712226283847d1112141c0788a0b13d20d742ac82b51fe522262af85870f561c2444448c390ea166a444c87524d5209e503896f234a28ea3f0c5730aaa103404046778a66056c2ba87e1098619dc80a481b90d21ada37dc2c10df5204e4b691a314711bee18c88888dc3330c3ed462788ce27f230ec46f128107b60fd89e6835718b430e40f181d21b845d581ed0c4e173c07481ab02aa0b3c09480f1116247b43e446e18aba0b3c0d580e90252189c2e781ed0a1e1424370815514391b8616781ab0252142428780f101d20da40aa818f15561f247ca80548c4f0b3c0d580f101d204a40aa87870a1e142452845cfa21e03a20f6c2cf03561e1c07841d18fc61fb47ba86e103a101562ae881b00aa2dba0e8c1e500ab3dd40f381ed00a906ae074882701d207440d5918889e7157427b8952894329242848a4a83a313cc2ae81d113e2463c36d89f30d02204a0e8c2cf01d20df40c7808d0a0e0cc436d8b75039a1a2431688cc828f2c84525408d86d2161c8cf82450f561c243f286fb039e074402a86b50d6e051c04685cf0942000465887bd0812101c31344f389e6157407485870f521eac7ba87e5119e0d9c35b915511a645b4461861f142611f446ac6430ca9234e279855d0b0e1eac3f28503119e0d9c35b87a91eea196c4618942919f13cc2ae85870f561f9438480e924f204e4943866b06620cec466c37d0541230e7f9833711860792464c059142513ce279850701d20df4198918f0db607345ba8689019e18b43148059251513ce074916d06fa141c3f984f30662463c5ba86db039a1a24067862d0c5223045628915103513ce074916d0a1214541b2918f15590d96279834b06ca206c0f2838703ce036c4488247234d230e12e91a691832acc2848ab0917f2c84017473da31e00ba322c0472265019e14d865080c3018403342939d5631241188f0681d303a41678b83049903a614986c50c8a03a4054842f05260b3c126865b0a4215748c4854913a226ac312817d08ce2c2c47c899d0a0e2b5a322c0e9015210bc14982cf049a196c29086c50e79148636289d4852703a421780a9052609ce05489df00b226ca12ac5870f523dd459080a913be34444d940e9859e09341be86430db62dd4344807b0c8a14842dc40b58e2a1c5c1398cb0812f0954074840d016a025a14fc29f010d22f6041829891770b3c32d824c8447088c6f748ab8a1e2762453c3e71e99228e6468bf709ba31b23bec5110ef90be634e82f890ef176c5bc41a183260682438c03f21611aae23786aa8f5b0d942af81ce8b4b1694884479b81c242fa3bec5090a1e276a126c129099a000c0c3817d041e35dc8bb824c8e7b274c2428559099a15fc1d18b2102fa1c5438b875111f209ce36e82728e4f)) (q (ReplayFast.packedGroup 6 0xbd4104814701d20c0c1bb89c886070ddc18242f593820b64222424d88ce26f2104d10f011b1564104854501190826018808d037f11f42c1408d811a111c2af87d30b121ea43d58f750e1206fc7fe81d0837f111c2af808d0fa616243d587e50e1200c429983690f661adc8ac86e70cd6187c09c80990ecd02360468031082a0e2a046c0311706111c018808d037e0824424812906061f6c17a844884131ba400191fd08d611220dfc155011a111c1ad871f061e11ac3ac82090b350236223855f0b121ec43af9007062e1eac3848f6502721ea47ba81e502e209340c781bf0a0e157c375808c8a8b0e2c0184415882a118c2a280310b0715cc0628633112a3f842a787128a8b10542238cb30a8a0c64424454586b60e1c1878758882b14cc223855f0b121ea43d587b11eea1c243af81e51eca105480340ef8a9e1514077927a8ab32e0c018430f8e123d9409c87e5006214cc18787b31fb22cc2280caa90a1e2aca224ca7b05b22af2223c0310892111a279cab1156e101c88044ed8d1614b437e87d6892b083c276444780622e0c887815f0aba125422386ef13f113b6160831b087d12564fd82d91435111e018815f0aba2e0c24a84710bea111a24ac6ef13f9111e3a9800282bf18cc0e083b90716031423e908b1fc22e540af853324f50a162ae835724923fd42c482850f561ec436887e50ebe41041698386810314cc2be848d16ee05fc0c084470101113e23786b2888b02a43da442f8a0e1e4a1dcc89511090e462b1882a87131aac06a4353831e10ba1a5c55d01a90cf62d585c685bf000c536424d84b200c20b6c2cf049904a61678128817702ec4544147831e210208fc411104504160c7883e81cb071c24a40af8232417a018d10f0061016618b808a8063041402c80e5148e03c451c8031015e0d2c5248825160902be08280e500b2291c0788a3906c600c42ad8a4b0dc229240ad9049028e409438a87e51716399a02cc05901e204140728a8f0062047c55986e11562056c8249025015d047e1a58a8f1562183433687e90e760d7c0fd811e820b0cf440b833d05be0d742ad852d020a039401880f1069628ec0b68a3e867b0b7c07880e5020a28f4018834b149e0cf452b42df820a0b7c1a9855b0712294c23887528713041416f835306ef0d74064435381e2290451d855b0a1e467216fc0f106ba04140728a3d01922962135c2df04d505b628a83ad10f205b2082c059020a0394018834b01ca157408283530c12463c2718a80867b2c1428a833d0fd90d4e8c7881a8697056c5849049008e199a19ec77b07210c162ad88c2820b0164018810501ca03c41828aa103b60cfc1a184e305422a0a182c30506b2032440d430586fa00c408281db059b0d0c150410580b2039407882cd0b520412166c0e501e20b34450830503aa2a02182c7f50db50b364508a9e82db091440e817120ed041655086091589039608280e509e605b418280f100620cf42be80e5020a0b343f191890d950cf60b680e5020a00bc18289790aba160a0b6c0e5020a00c407887a90f563dd43f2816d165a0b364b6868d06be15745ce86b482db0414491802e81cb05b418280e482db1ea47ba8b2d01cb0b34082816d01ca0e444aa871f0a1e00ba166c10502da03c41a9895081cb140c0b6810501e22544072895882db140401881c502da14b42be868b059a2ddc246806902fe1f82166c16d020a463c40d82b521661fec3ab866d0dd905b60788105005e1574450816d059a075c155833d0f920bba19ec51f04ae18a2166c76b119505b64b982b503ad047e18d82e0820b00c43b28343186e053c90a80c315a215dc2ae810501b603ac9248463024e01f489d80f6820b3a2c00e807d023902be0fd8dec80e33a2c418811e806301c4082803102da02bc116c37d0c861b6c28f868904ae2d920b6c03100e204142af80f111121c2438887ab0fde1624233860c806300c4078822d01e640340b6837706fa1b6c5a682cd0eda147a0b6c22d0062489c80f8071020a0e2480680f102da32dc6ac8149077108b603881050abe11f419e80550a66161c38f822d14890cf603881050062036c07887a100aa0d2c8fe8a4914e63ff41248f750e3647cc19e434b95220d2c0f343b992fa0284524438981e2204a0e8c00323aa29ca082c071006204144a180db08de1574924410580e227ac46480710aba2844377805513f101c6038803101b6079c38a855f1eea1d5c92481050b1603c42358a3a820b0d6c06d81e71eea1d5c1c487150abe1112038c0710062036c0f38f750f521d5c07881050b7e2822038c03101b603c41dc81e71eea1d5c0e8835900e20e1c18c8940877300c406d81e71eea1d5c02a85bf01e215644f441d18b7e27a202ac47d0c861b6c3428298806300c402a81d11bf2157c68580e712c2190c8c78e630046113c46541d19bf2250a02ac03103a201542e1855f1a16039c375858908d6113c731864312c501562e180f112a2075400183b912e6063c02a43b9a31e228401141d1806203c41ae8df9128203944a483190f5e05f438f802e81cb1574304405589360d6c2af876b0b121e0402a403181ca0ee401886c9015f157c07881d10fe602bc51741d1951e29c47fe82c110a61c52018c3b90abe03940e880f908221b2438f8587149613b4018458788fa14cc38f86270b0d) (ReplayFast.packedGroup 6 0xeb420e8422800f001c00b812902be02c4362871f138a2a443b9846b1519057e00380170252057c05488950e3e1b140e8c17f05b606064dc880b14e505fe4d5880b1491057e00380170a421b1408fc11f02522acc44a8a4b030229d2003c0170252001c0bf80b10d8a1f5c38f855d0c6e1a2c2be852d0006039c1258ffd151e1c640af872f0f3a28e20bfc007002e04a4058852d0afa1a2c2b287d7054e18ec19f817f228213fc33f8fbd09262bf47b381dd004248c4169823281631b1454940078d8a02c41b18017000e1c7c168815f05ea27e453981d1145e0b040a4866d0e0e1c2c388874b0e761fbc172825f08450bd67fe87150e1248cc4f591d514910b4600b80b1000e1f5c38f86370d1615f4296855d0496284c53886d31561092e233848708b227e438381d0800f15741b18a1714ea001c559815f149606061c283b0800f29d447182c10762039c20384870e2a1c6438b87090da21d4436f874523aa46b4125812b08ee2ab40a283c9000e1d3c330831b052102c636280170162057c3b2833f054e0b42058c01702520604296857d0d1615943eb82a702fe19fc31d833f228213fc57e80e503ba3ef4249923101620b4c0104181802e29d455982d1247e2adc556851505f905fe153833f0afa05fc0c080b103ba150c27642d194ea292c1b182bd855207ec12482c106361c94358874c849b039c20a422b863610fa106c36d08fa0314319821d175a196415e838e817b080c1298872802f02f488788bb002d01c62af851105e9005e00b911f0179005e1aa855f017a0dec8878071002e0154187810508c6248c2c2850f13b226b43df8b0a802f0d542af80bd221e01c400b846308fa041449183b2802f0d5426680bd067a443c0388187049a0ee410685110afe005c7ff420d899a061c19e855f0afe111c2c08b21002f1c5c3a2817d067a087c10b837b099a005c10691b3116e0d0445a421f80f611c200bc317042e05f410682d10d460afc115830d043e005a223c2171bc22c847ba87a90b0a143c11289c7087e26ea126c4cd030e085c0828923088e09340be820f1b3a119c15489ae888f157c1d9c5850a1e271c1b483b286ab02f48878071088e0d544048895062e04144cd8999087f0b04073820f087d111e1bd910f00aa0c3c082855d08c6111c4cf44458a1e23e21aac0bd221e01c42728581088a11f41aa44e5867a443c2668217088a0ee40c382d902f213e427283291b3e368c10f8d9489f327a4393800289cb05e410686a3045607b43b184b38e2e1d14303422b9b2636441158d9885a31a843518fe705a10c3e18785d886ab022c88783550a220b621aad10f06a90b6616c899a888b0414222899b06be265a1aac37b067a390c82686a10d460d041aa8fe70cb201ec22244958c9a1a6407643b387662762238c6550cb2112631d84f8876726b43df89bb015a0b0412482a90765111608289a11336265c407899885af21343dd8273827e050c50a41fd964205f41ab81d706320b0416b40bd83fa01c436280e90aba09cc02a8895088a02f428882f50006168c54640bd93723ff405e8714888b03a44fc8a0505b627aa1c2d2330e2909ce082827313722e0c1c242f582f6211a0dac485036907f636282f500e2057c02a844508d629bc0fe8a44888b157422284478a1e249a222c55d142229bc522836904923ff438a89270da222c416081551519105646284cf08ed0bd620a822d05e91056362855d099a1f4c493850f0a0229bc20380e71ffa05f438a90ff099e1d421c2c9230aba13343e985850a1e14045088cab14890bd636282f4861f095c15043058cda1894213423588d60f1c29c88f8841b36a46cb821f046a36845a08bf680e31b1403840bd9372271491989aa80e302f423e80c300e21d941a0833f06860c5431481171fce0e12038c4cd0afe01c429b9223074602f40c3820d02da1d9461b833f0b920c547e0830f02f6360a038c0bd08fa030c911820d15a248543e38765186e0d0c0a7807101b61b142ae8304862b1a248d743059162249c2358a6f092a2a3217ec55b105d02f636280bd24460d4c10689b9244609ce4e889cf08e2332205ec6c5041a488c3e982731126488c3e981c504e63f142ba81db231a0c0c19f80bd0a92153c24886c10d7e437c10180b10c7e18ec09e82d380fa18442fc420d8d8a0c1436d86810c86310c266805505fa06643e9835313a2273c187840702fa143c1e3910109ca370406d87950d361a4c1518afb0e9236c46e2820d138a0b4c18a430f899a15fc29b83a3139e05f45a24305a3121524621805505ea0c0e33b918c85eb1f4c139c55d1162249a0a5c55d19360954266820901d209cc8ad82f5133622544d480550006061c7fe817d1eea052c6d742f584aa0154139820904aa456c07484cd112a061c16c82f506c605f4160825b1b5d0bd61b189a71ffa05f416087151b5e477416b42d993320b6c4cb427384aa09cc16c80e700aa000a16cc55d041203a48cf850f138d09ce104825500aa0ddc4dc855d0dde273a12ac20904aa0b640a3911f04e50956104814706960b6488f82f51156095217ac9150ff90b66104814705ea274416c89b9170626ac3e984b285b308240a382f505b2274217ac20901d202a40a3834b05ea27244e5817d0d8d0bd61ab820905ea03240a38b8304e50bd610480a9028e))) (q (q (ReplayFast.packedGroup 6 0x87c901868521be03b431b825f00e228043fc89f280e308cc125406d80a21ccc003802f048603cc0c38d0b1b1e05ec3cd4051800e447c0184007816a11bc02886db0d022e0c003806d017602d407484af005e055406680710d8a157425081ed1181033602891890a961b6c34286810c8e190c00380bb01d212bc017833100f604140e6850700e1014605a846f0176001c05a80e902aa03342ae8051000601b4257802f05f61b1428481dd1561033605a846f00a2000c05d80b501d20cc406684a50aba0bec28381cd019e1aa435686730e59033602880030d8a02d45c987190e5e037c03680bb01d212bc0aa855d05f61e7425040bb816a01b40288007019a00bc3ea918f0fae000c31b80bb0d8a28e2066c0b508de02d402880cd01a2000c5c186c500da01445478a390aba07b2068c6c5016a03340368051151e15740ee82fa819b02d402880d11706033400140d180a2034400186db0c86462432386810d0a15042a5807b020a184422191db0d8a01b4458807081a302d4066cb931eea1ea42ae817f0d8a01b40288a8c816b058400380cd01d212bc017815501a212140be80b503c9058600380cd01d212bc017815501a21214284817d0aba16143d48f750f1e1e1422981e281a301b400386c512f903360368051000e1b144b640bb855a0342036c06d02c23e8c621816c80db001c399802f046a08bc0fc8051017601b45c1800280db01440fc822f046a001c399802f01760a040368353035607744e440bb817626a2036c00701e605841bd833d0e6603340c390df00d908d611781f900a2001c49789510aba2e0c3ea80030a2209020fcc1f9045e05841b7837b00a2001c399833d005e08d400186db0c860c3c807868516ca118c24a862d0ca218bc1a9834b03da272211ac1f9045e014423a823506a6272211ac16106de096415680d10c6e3fac2a0818101da1a14003828101e6037c19e8051046a1dac29e423580f609a20fcc22f00a2001c497855d0e6600bc59085111eea1ea40fc8584845f10f40b0c22f00a2001c11a911f01d209444d4855d0e6605840174251846a03a411780510486000c02880070f4a037c4cd861d04c508d687b80070e6600bc1bd91f1045e01441288003046a157423782fb0a1e28ea128c37b04a108d6399822f06f6014411a800304a30b34230423597261e947ba87a90aba22b444d422f800e1574028822f01d224bc399802f164214447ba87a90ed61612117c00706f647c4028822f21ee2542117c0070e6600bc117855d046909062d1896e846b014411a81f988c609040fc800284830dec18741f983f22c8211ac051000e2c8438c8f750e5e1ea42c2850912e6196c00180e70f3908be1998809000e15740288155164205f438a87090ed6111441341ed814a189459e8b5301c21dd43bb8f750f56078c269858483b30c6441b4181a04a43340ef417f8a1e226a068cb9301be212a038c17d0e0623e202dc27704f217b4128804708620342028c17f06f60904003817f0e6600bc028805b030208ac4968071127d0606003817f06f6016c8f880510e660ccc017822b05de253c49f83630e2a48f4910831b03f61ce44b3868123a20b8202dc00702fe1ccc0178051087a08ac177892d0e2e05f428886dd046a258a028c17f067a0dec0288643045e4132028c00702fe1ccc0178181030e001c079805100b506060bf833302fe202400380f30e6600bc0c0822b03b20384167817d16421c5438491a503da0c6c6878ced031a080a0ecc0f3005e13042ae817d0636488423788f919da13548618d1c830305fc1b7837b067a06042ba81d90db6190c8c4900f04e31a1434c86510a920a8434d882083b305fc21e8733030e001c01780bb00b703cc3cd805a817715740b0406d81762dac02683d300d906ae1a983890696249a0c0c17f0e66001c01781d9000e05fc399802f087a06040d585110a1226fa0d5c55d02fe1ccc003802f1246226a0c0c17f0e66001c115802e819b15fc066877d011214dc651417f8356001c362817f12620d4c00382c11ffe084c38a86810e121b6c3988961128648247b6895282ff001c0d5817f231e190c323802f030e11bc070855d04e2415c590817d0e3a23e46c48d7f099e114429f417f800e03cc36280e1035609c4035871f19f205fc156818084e300bc0c3805a849b1a2c75441ab800e06ac035918f0d1614b43c58005059e0932002c7d70c7615942be8611000a13b2126c6a521b240120d5c007005e07643628007005e06ac287822b14dd06ae1158007118e06aa0eecffd0e321c7436f824c83b31b6c340922083571574493415fa04a43340ec41058c8e06ac2dc40178c36415433888bc800f057c003810522b60dec3998017067a11f402a855d0432087c44a8685240603b486f863703ba097e520876f000507760ee8a01049727042568a3483bb08cc1b181dc8467395c40a89b283bb0af44f9410582be001c39980172446041430780070e660dec10c80171396488c4d181dd13822e0c65589b283bb0b041b082711ffa121c4d987150e2e18dc40486d10e8a03b418b86810521057e887800682530d7c18240b1858209240fd831b0e99001e00b8007231e015405883530a4102c6003837d061e118c8c78055231215042a48b830d8a005c2ae8ab314962ab43128b0b142e0c0c7c08ab70162) (ReplayFast.packedGroup 6 0x34600184850cda158c0668a27080e462c65887e30efe2bfc4fa8b830dca288421a8a02819b000c02a889514060b6c4fa4091800644fc1ae809106320b040668ac9080e04d45308b8315162b0c7fe84650e2a3dd459c86d10eae0a1c41b40cd8006015444a8a8b09c62982048c003227e0d7406680d104b22e0c18c82c102fa07f459086e3252a29fc38c87170276051423284070dbe1d148808115061a024430a821081a3000c1ae82c103fa075c66d825b0d021b6c51b40cd80060d7406682c103fa075c12d8a851706296a066c00306ba015444a82c103fa075c12d8a368197000c8e6406580ca1fc2064cffd080e0f1c23280e71fa5031e0018071009a25744bb8819000e00bc8c7808d12d61f5c12480e7018d01c6003802f0a5a01c4001804d00d629341b38a95000e00bc8c7808d01c229dc3eb8249018f18dc391406b800e00bc2968071000e00bc026918f000a0234126831700d502e60ad8b9b231a149c5848645242a06f47bf80b9018d030e440842f0186213c1f98f3881870ffc79640bb98723b5c0848cc0816f000c52681fb1529023604680b580062d72054c003149a0adc4c0408d800626044ae82ab12d501163248044809b2e0c003802f0d160132038c579112d01360798007005e14b42ce80cb018e46841ba867f1ece01348a083d1038a15f467984930d7e001435280b306924112036c003152a0d8c160842680d72cb47ba835d165101360ab814f016d001e0268007221a1f1c9398b590662056456d81ba800f1a3c0034069955603842794007800e01a48bd8003152a25dc5c18a43239a47b456c4069800e45ec00380030db64734340921e809b2e0c003c68f0006001c02682df12d60176001838c809b443c0018007009a0e340018007009a01744ae800313022164590405d800605f41b98f6d131e076c4c98051890a1692026c00312ee2a540be80df03d23dd43ab803d86ba07fa003c03d0a6601340018051000e25ac001837f2292075a028c1fd000d01363f385990a9211e4181403d8d1e000c003803d009a2a2424282cf165a3dd438e87570ac22a147b68a3724262b62026c007060200f6001868f132625ac0738031131e3db44ae8249001f0d8c0074031890a158438e8ffc800f1a3c88780031302000c53b80df06c6001c5268249001f017438a81e6800f000c007800314ee12147b680071569003e7e28ab8800f05f42d24003800e00c4078805101d202341b8800302ba18cc1a881888007001c018805101d202340078183000500c6003803104aa01540078003007a001c01882550412003c028889503461fdc0ea89a8807b001c018814b0412003c02889c51526157401e85170e3e2a4201ec0070f0d00c601e80310e7a003c0038503000e210c4974031800e00c45c1803d801e000c01e81f5001e000c003855d0dde25ba01ec007001e014416a896c801f001c01e814700d60c9c0078055231e1b6c0178e230a221bc2007c06b007a001c2ae8b2b000e00f411f800f00d60c9c0a382cf00d2013444a806d0e3e27fc27189f080db280441a89f2809b003c01787d70e3e18dc026894880d7001c01e8147031e01ac02a918f108a00ba035c007007a051c0c782cf00a202ec44a80cd0e3e0742034c0070751013600380e313fd00f601e8007009a082412a814b00aa0b3c44a800f016a0b648fe83650e3e26c2026c03d009a01b48c780a9005d0136003803106ee1f5201ec00f059e0144003803d0412095402a80cd133a26e444a87d700e226aa01ec051001e001c3c48b83006226ac4ce91a31261003e003806904aa0134167814b00aa22540648327007a003c19b851b14fa20d4529403d800e0324026806904aa01540a58577018600f4345806a8193001c0348255059e225402a814b04120134064800f01690326026800700d2082412a814b00aa0b3c44a847d0aee030c05a868b054e0cfc18c8c59161a0cdc2e48fc70c3e20f205ac9c103aa26ca035c3270aba0d5c00383870f5e066c19b875d02e2187c283877b234211042c4403d8aba0c9c1ab8007007a20743ab85171eea3ff45434069800e02d42ae8069009a01ac27b80070062157438f8ef12002091205ac04d0faa02a61ab8007019101ae1ab832707521ebc443802e80d30b3c00380690afa1a2c03580a9006215dc3eb82a7067e1e7c7b385c9203a05ac09990610a0901a6017804d000e01a4018855d0dc2001c1d484f7126d01a6026802f1eda2e0c003855d0dc2113c003828505e1013600380b504aa034408f800f8d1615f40e2848d1fba149427d840b081a01a4007804d0c02494c62c411f81a2001c05a825504120b3c028918f112a0742068c0b5019b001c12a820900a2052c02a811f13a902d60288007016a02ec36d86810a06033205dc051017502d605a800700621e0c5c18051000e1ee42ae85890f523dd42bf80f30d8603842408d30819b084c49840b580a202d48c780bb800e1e2205ac0510aba001c2bf802f016a0e8c8ce40b5816a001c7b68030816b01442ae8007028e02d43d587e5017600c492040bb800e0144167855d015202d43d587e50d1a00bc3dc86e11706175453940b5815200bc00388b28153001c054806b006101c631b8ffd089a1caa036c0070f3605ba028d22300a21ccc19e85cf06f6001c0368255029611f402a88950aba)) (q (ReplayFast.packedGroup 6 0x7f401143c386661ccc404802303a2092437143b980f60346257802316421c5c36e817d02aa097c068815880f705c41dc82770ad605bc03d873321ee008c949820880f705bc142807b054204167fe8f750eae047a03dc16f050a463c8c486430db6191c011818705a615242a5868500f60b641908d7b252a041412f869b0272186a1dcc17102de0ee438f836904be1ccc1428d3d064205dc10485570be10ee60b780230ec61c5438483b915e60a845c181d0877305bc01187631eea1d5c2b48b07041205e408f8285065e0ece0c391c883df07bc11743b186ba0d9c0de41f780ba0a140b7832103ed0ea61d481ed06b6060a1d4c35706c2068a1c6c22f0786068a1c4c2110d5e0b7a1c3c1ed034648f412a427b891a1a1c338827a86f31ae4041849e86e307b415c8212861b2dd410f43058e2a1c5c3a2830d21ce1b42013c3d7004d0b8e1b8857504aa0a1402e81ed0cda01c411a814305820d8c18e82e30e6e3dd42a0830486e30a140d1836906e215cc7df822e86e301740f681a30a8209548ea87071eea0c121b2c2c10e3e1a2c12a802b1f5e05241839294860b4624182435f86ca0e241c3838d18d906668878198853f35fc0c88d4a83330de41c9834303320a7c23f808b0b321a8c09384370cb10a7e020829e8333022c1af837907260d0410c911b1f7611fc889919506721a6c35186a10a5e061c0cc86570cb219041d880d50752007c8698b6302ee0dc41f883e51b6d0ec647f870500f50ea60c3803911490d7e1bc82191f7645140b443398406409401f812684d7084c0c187f30421074e1af826b03a50b5e1d4833884e70b5c1398a0487530e9c0258f78874741742ca439f85be0acc0f64141828207d2052c0a3014a00c21c7c20f14e10b361668285055e0a82192c32503f104ee556813b14210e361c483e5190d0e261b2838707f60f8c637438787fe0ff4453436591063d0c20083eb1e89061618f831b1389007e1b2818510d6007a1c2cd87070a3042058c73501610e160c88d5286ef36140c88d5086e337246e183db1b790d960c2836507e60f6c637436598c20f9c792429780fa01fc08d81190cc60b9a144c297221109be144826e851f19ec7bc4271a49e1be20d5cb93243a1c5403787090912070a09dc1792529025623f8952806304ec4f58095132e06ac67a85350af6279c57189ef04e227a465984af13e200c44f94271835633d44f38095132e44fc49e82b30b4109be0bb828e812b063c0d58997012a27cc87489f104e224f40708529127a265c4f680750a3230341378d00812b09c449e84cd012909c60d5847f0b320d9413889f286cb46540d54271835605e43b187170dba14bc4f880d113d904ee399813b221e265a09dc13b035614bc889893d012b06ac2bd89f31ffe1c5c36e87190dbe05f467a89e701c202544f584cb0d02139c4f6413b93e2443c39989f3027609c44f3413b932e05e40d5857b09961a0409d8f8c84e333d40d5426b8e1a1c2c394873b04d5076e1d28beb033a34da0c0c4790cb102c658a8acf03222c8a026c20906de0d8c0c0816f009a076c0e8825f0cda43cc05882a083030dec1b7820906ca097c2ba831d02ee063c1b1833d0e66061c88f81d1030207ec6cd8d95057a0a8436d91890c8609c21b2c31d06c60b040a1866d05c61cdc3a590f30542092488f81d08253158c094435581ce0b7a1a9c0e7050d0d460488334869717742f18658866f083c0ae430f868240b2182cffd02b90c060ae8cad22b10bf6342867316ea0b24353833f10ed0bee062863323210bd613c82f188f23f62172c57921d90b8672684d71c710b660bc839e8007000c8ff42d580061b9206ac00301a907be00181ee83e7000c0f942d380062df2168c00323950b360019148855b000c44f42a5800626d2150c00312d50a460018a36850f000c4e142858006260213bc003131d09a6001851c84c7000c565425f8006264a12dc003158d096600189e284ab000c55c425180062a22125c00314c109160018ac28487000c515424180062b2211fc003157508d600189d68467000c475422f80062ad2116c003155d084e0018a428423000c5514209800625da0fcc003139907d60018aa483e3000c55341ed80062a520f4c00313c9078e00189a483bb000c4ee41d1800625720dfc00314b506f60018a4c8377000c52f41ab800627d20d1c0031431066e0018a208313000c51341838006283a0bfc003145105c6001894c82df000c49d416d80062a120b5c003140505860018a8a82bb000c53b415b80062afa0acc0031311055e0018a9c829f000c53f414b8006295204ac32102ee0acc06f80948207040c0f841478ae23e04038413b8f2a1c748844135810618b4152411f86ba0abc58b411586b641648cd4109841e05f46ce40f1a4762e7a074c0e906fa42ea074c5a72309038e19f908081a312142858c1c819b15c458940c98006024454a8a7701920b6c52640c9800629dc55d800301ce225455a840710be2aba048c003227e02445078003154e033459087150e1203445c181bf019103460018a4315e62a8c02a82df019620d2066c003154e2a940668a4317062254064c2df1546032454e40cd80061214590871b0e3a15845518055078a0b7a048c003227e024451580d1019a28a40018a2b045a000c51384071406039c37291011441) (ReplayFast.packedGroup 6 0x17ac34e83c2831715f439986cf078a062c18b8331033215948c4871f093a1f5c15386a30c6e18ec19f8349004207741d881cf046a05740de81770511077688580b304f9073e0e183830eae3dd47fe8fff050d070e15a82af052106661e280c683170a9c19f83470fae1b3c345818b0d4e15943e8418b8bee176c332416f8a3200e209ac579074501d603a8038821711b401c40bb817604d40854163803e42e432b412386520dc2075c2b70576291a043c1c303160352006c00d002a021a01ac03501d6048a07bc0350c2d006e00d801501ed030e061803882b70cec46b415983da19b42b18317084601b43f480b70e763db441d81a282af178c804414f878e00e20a5c14b165a1c54384805d223e2c6c109414b80ba09840f6413b831e09ca09ac10d020e331a096c6790ce604d203cc0790071045613b83250469044e1af8038820b0d2c1e040f18c9a034636c8038803f007c01c40c780ba00f203dced3009b0eb401c403d807a1a04026807b0db6034402682cd03ed01ee87b804c807b03c401e802302de0134063807a81e31a2c01540c795f62bac12f404d809a0a1403d80c702de0824074821b054103a6160832706ae09ba01ec07b000e008a01cc03d022a08b40748aad21d2045401e80e9155a08b42bd85290d161f5c01c86fd0a8609fa01cc03d022a2aac08280390742273a074c115007a03a40828039082203c4096897881d303a401e8115155208b42b7827e81d300f408a8aa9020a00e42b58369045a15ec4e78b210e2a1c5c38487452252073c1cd8aab02722a34297867b1a0a131c23d817b076e044c07486bf14de1a04189412d899a041401c856b007a0454116847f227e273c09d929305b204e4546839f1555045687b812d022a443c08280390296058c29786e70132055c51d8159173e2a5c0a790f7020a00e40968b9f152e11e408a4159a1ee0454889896e82af04b408a810500720284579896f22ea2a5a0a5c14b025a04141cd8038829743dc88789c7221e052c4998105007204b48ea89db01aa045423c86e7163602644d6814f8c662eb4682414ba21e03542098114825b1c1c7ba812d02961ccc45f412d8e0e3dd4590812d0e66443c54d832f02ee0eca0a5c115221e06647fe89ba825b04b408a87071eea053c0a5852f22264a845968982829f0b04082803906363eba0a5c115157a018c5908ac0825b443c20880d5022a1c1c3a08be10d02421208ac105007243dc0ab910f03ba0e6c3838f750e662c841224105a44600f4116915f020a00f49118aa9022a29bc096897908d2101c2bd811306121b02096d14f0209045667a8105807a08b40828c43029d0416082803d045a443c0ee815901be07cc0bb84b303c1041601e822d02b618e401e822d029618940828157221e09b40ee4105807a43dc116403d822a07fc082803d00720d6c17b83d101aa0c84096852f0a5200bc1d2898514f63e5c55e412d820a045401e81ff02590f4608281ff0a6a04b217bd15f020900f6082915f020a1a3c01e80d4822b041487d82f703fe041423f913f229e00e41ae83d1022a26ec06a838b10ba26b208ac321022a23a456043d18af614a41c883c2879318ac31d865485ef041489f82f703fe15ec8a78d0500720d7415789bb14f634f41d28a6514fa0f16294849c87871a2c37f84fe85ef11fc08241ff99ea04120cacb110d9e06520e8c335180906063198180820b0dfc082815900ba0744038826103b9074601c810502b2074415c81f316361c243ac81d883a3052c08281f306ae056418c8b830b76053a082c10503a207fc257824483ff0744082835d16421c547ba87090eae0bdc0ff814e85ef462402a8b830a82056c0a58af31f0200e20e8c15703a209141158cdb0b9a053a0e8c35d231e0bdc0a7410583ba0744122918f020a053a0e8c1dd06ba0c840e8814f1706052c1dcc2b511d107460ee835d03a10e960bd83210a190e7e2b6852f07222b5201ec571007a455a078c0f115510e462a18f7086e325040528a08865322e44b841db87a616dc2da8fd5002600542e041a1874a06840ed427786560ca40f641418006078c0fc814904b1000e001814103050986130821b033509860cd805d06fe2cb47ba875704c22e0c1b8419b86fe03e402e80f301c2066c1cf8cf884c30d7458b419b833603841bf818f01f203cc04682b302ee2cb43118ce70e3205ac0c386df1eda1f5c900816c83372edc41c412d80724a841ad812d05ee258a096c35b04c204b453c403d8ae245342bd91890a5200bc1ae832106fe49544744039833615ec01e899f04ee281c1b183b9143e43ac50e803905820c741c8866d0e7d09de13b90f714210ee613b8733142100f601e819a84ef0d740cd8cf513f600f44cf857b03a2287c87a85290d16150c37f867e83a30c8415788e8807b33d44fd80e703ce3dd43ab87190dbe44fc4a285352542286c8fb86371fde00f450841cb880e2ce20b8c3bf0f320ef20b1c1cb02c50206203878d15fd0136026807b810209dc03d81710772074414282810ad203cc20380e71ffa1c5438487510786082425781550046121412f43c3a3aa097c299871f1a02008c2688cda83a30ccc42b880903a10ee6040827702e20a848c78b83004620140e840818102154c150408182e20da403d83b904120f0c1428ffd0e2a1c248ea825f0102)))) (q (q (q (ReplayFast.packedGroup 6 0x1662042c297221e03a413480f9021a00ec04292a119750af615e8d231a5207dc69942bd857a347c13d8d2a857b07841188d24856b00d402682bb14e10436070810c854f053c017410d852e443c074826901f22f2408682a708f232ec15a82bd007209140cd8d1f0e42349215ecd2304fa07fc69987211a510ad685287a30b563f3415a8d33049a34a215ac245033634aa153cd2d007209140cd8d211a4e34bc023906300c64a3a150c2b1056e0a4214bd10f015109a68878268852b001c01742899c8a09f4713428598ea0774640427f80ba01c207fd22701fd09a629a8268807f00ec01f830e84d314cc07c80c700e209a4296802e84d303e406382bb070d09960fa8485095102be1de80ae806b03e415d8034844730340838cae83d72fac26e8c0881f707ac81a80fb04ca088c6ec42658d3e383a090c12104de009c61d4121987e00e477240fb83d6193c2fd8699024230fc6258027187609a421b861f005217ec07d41218c3e00a42fd826f00723bec772843704fe03ee07d812120520992090cd4f072215e4214924e81f708dc07d8121004509fe26684d92182369a134c4cd09b243045f641eb83d6193c13441eb84fe09141348dd903d631142e986990d3e312c62484d50be619743268c470c260e7213fc2690c9e3bcc77b869f0d623bd2134c269187e09147764269840a09bc61e426581f6048401e425d8af23f72127c52d07b1082e00483c083a7097c242817d029e0e5c0f341b984da228a085c077021648720dbc571000e444401741b18c7a21ba0acc16f00f2082a0a4c36906ce00c20a3c25110c2098a0a2c22f02da21841204137a45e362a088c25511d2098a077d10901ce03bc432410f91d20582077c7150e321d4439784550f3902b605686250841009683682950bfe009206ec3490bca038a00bc001036206e40db91132542005a057c0dd1c7239340f08e2a802f02bc7b4802f16ce1a5434c8621002e1a0c06ec0dd046209ec71240dd9c6e07dc71440afa222150c33f90dd04c9028e6808cfd03c233ea050c0e1012f053c67e407f81460384234811117661bca01aca73056225f200bc2e11b0900061998001007a005c0a68035066209fa01ac001007a005c0a68331006a01b600280c8806b0cc40f68001007a005c0a681a300fa01fc0d881b9036e0c5c44a822f03e601b40778097006a0de4165912a812f093c0d881b7052e04dc057406d845e093c12a83bd0292440c026833f015e35aa00bc001007a0c5c050833120fa03740de81ed016e0ec41608dd900da005c12a866d02b209743a6406d862e06dc0de81ed0582025c0d1856b00fe08bc0f7862521de07cc03682551bc219ac08d8bc50fbe32f204bcc37045e07cc0948de104aa046c8244017837206dc04b847d05ce124400b40dd86620284000803d036e00148c488cd06a215046ef40a1800200f403e81b1037206dc1988b4120fa02840e180dd04260a441078d9d1d4e356c73582dd1d561a5475684d9000a092a06ec0dd03f60b7c002810903e1037673e8d931cd60c2c74186991cfe08c473d80050d123f02050c1bd02ba02dc70e400186620ccc07c8285028e06f414481b103720c5c037807103da02dc83e81a3014208cc0c7856b03a605140a4810f1bc635d406e800102fa1e5c134414785120ccc07c828500de051c19b8b42828f0a2419980f9050a06c40dc81b700ba01c40f681a301f235146bc814904aa05f40178147091a0b8c26184c50bce10cc1c64289866602a607c8285059a2e0c054428586ba00f417f8757000a3dd445f427f800a024201cc3f7007109f61fc803884f70fd401c407780ee00e213bc473007109ce1f9803884e30fc401c426f87fa00e2136c5130071097e2858038849b0fb401c424587d600e2118c3e9007108b61f3803884130f9401c420587c600e20ffc3e1007107de1ef803883c30f7401c41dd87b600e20cdc401007106661ff803883170fec01c4095812a06f209dc13b1099051e292827a828342b41384135800a10ea048c37f012101ae07c806a81d303e40a3407181f201c201bc5dd2011001600284ab0a521a2c87a81351f1219fa013c3ef0071001638f8027000a1a2c01580e9007a062c2be856523120a9c07980e1067e00dc2e48fc71f9216cc6734037806e3d9c2bb819b01a900de0b4814119c90016013803d0afa1a2c2969189000a03cc0708037049a1a946818cf704622d841ca8bc881d31ccc0c58027007a03a4038823503da0d8c8c7871f02ba095433681dc81d31ccc0c581ed06ca068a013d18f004d030e0f68235102a068a013c19901d21c7c296818b0d16159444a80050fae0a9c12686a5067e0d2401390450c62192c5e780c281d307841ae818b01d20b7c14383270e3e09441608fff0cda485a074c19903c2062c2be868b112a03540748211071207ce232803883c30664399815d0e66062c0f683630e3e0a9c12a833f069219b40ee823510fa032c88181a283bb0b0418e817702864814884419983161ccc0cc852d20e6032c0ee81c303c20a4416f81fb10ce14b43458565000a009c352820517b907860ee81990a5a41cc3458565000a1ab43528027040a49420eec733033214b4839818b02ba06f40f6833707620aa415e8eae8333062c3998335031615f43458565042e1f5c153863b068e22dc30880210926) (ReplayFast.packedGroup 6 0x315a0d8cf1118a609f478f41a3989e066478a419584e638aa0c4cdc904e636f20c1c1831911061635182f8830708b47a74181830207741168c68830331e41398f2a826b04d47a48c8103fe3cca0bfcf5b04e632420b5c27104fa31fa0b1c16302d608c41268c8882d731c40cd8f4e82c732447af82451ea5056660b8e3303fe39020a5c14b1912318c13d8c908297052c79d819b1e7d052e13e80391ebd04fe09f8c7119120784631413f827e3cec1228f26827f00e40ff8f4e826b04d4794822d18c904d61398284824316b41db840e821b0a2460541079c66392c0ee8e40820304847738ef904e63102041c083020238ac0ee8e38820309c41048e2481ff0954026822e81fb070c0ae82a9037903ae3f98290806b04fc0a5403181b200d40188b83000a05ac12180e702fa01a40c48407029e0b5487f406980d2031410e40d9819a00f402e83a9030600d401881a306322e0c2dd816a806b001406681a3048600d40c182c1063244d427186810db605aa01ac243019a068c1ac803503c60c841dc403582aa05fc121817d006a1e5438e8b20806b121401a40cd819a05ac06c865b03050366066816b221e086c0f140cd819a052401890f70306092437180050485033687b8b8302d6060c002822b048502ee78f8f1103ee3c62056c5670346101c05640a9845e068c2038b83037a07cc052c56915e6438405640a38296060a042ceeb1dee07fc62640839c6a389c0fb8e4480ff32140ff8f4a80e701cc02d407781ce074a039d15f01a9016e02d82a500e60a1c124807706f6086403f81f880ef01dc11a407f86a6003a03bc287055600140f4818705a60d4c6759177021101ce15280d500aa0df401e80730c8e086432181f901c22d94123800e80e700f400281e9046a031c15c81d703f1016e5c180d5000a07a4143805b067e0d241bd823503fa07e488580c680b7035402d806985f6070418a847d061a420a02dc287007a03cc86f8754806b097c0a784e0806705dc1828b2c802300cc042807f00e6035403a8c05002209dc01a4011802200cc02d807301aa01fc15d8ab114260da40ac40358066021401a807301aa01d4605401180660cd40548085006a308403980d500ea2d54066801102ee2faa02dc03301f2016c04180c70669016e042803300e6035403a807f03a214bc0428035184200cc03980d500ea01fc07c867b00b602ec62a8ba304da2e94017405b8a5e15b401a807301f20bb402d8593005d016e019807301aa01d404280a2806b02140198073010601dc01a852f066a016c33d8068814709b47378c1f206a419434c81b880d3035407c802f04da01d407e817b19161f7c3e68bf680b714bc176867b0ada03e4147848d174a171416b860305d6434402d80eb0ca202943b84035857600d407f803300ee01cc06a8075010a03e403492430282028c294907301b20e3c61840a380e603e40349243028201dc01980d500ea0214017813505620ad40a78c5a80d333d403b403581fe00cc041833500ee118c03980d500ea021401a82bb056e29240a080690a52028c7618c5f190e40d417140ff806601cc06a80f904da001401740a381f2193c5ab8194810701fc019807301aa01d40428c0480ef01cc07c848080e701fc042803301f201cc03b80c703a101ce0428479184201cc85c8063083d01ce07c80850146490c23c8c21010601fc0748085184216dc5ad8033066a0b2433980ff003e2bdc15d82b700e626aa07fc6a30d320e4433440a3810a11e4610807f0066028c19a8063030208dc074ce171c3208b460240a388f2167c0c085f7010a308401986b901d201d40518acf01fd028e07c8063005e09b403a808508f2308403f80a302f62fbc3518bf681ff0a740d840e9857603fa03fc03300fe0aec07480ff856233d44dc40e9810a01fc01980f901d214a40178075030e05ec5f5408385320ebc04140e981d24a8403f40fd81aa01d407c83a7005e09b460640e980660c8c06a40d982de0b82051c0630a8d023e19181848107058c32b834b0105021607c8033011101fe14b82d0806701fc019808501f23e6c06c407f810a2d54019c08f04d20a5c88780e9010a01fc16580f908f2028c326864f01fe040407e8107059a03cc8ec82810066317c644841b01d6038c7d44033980e07840198c7118e6106c21c85d10c261ef43e087c50ed217bc1da8c7709461a4463a4107a06a426c1518bdb17a22f2c14582b4820303fc086909b01c22ee207fc107020203fc01c82d92136327a07fc10717ae333c84d82bc814701fc0518107044609e407f42238072066c66840a380fe03e41118cf501e6038405142e383ee31b2170c04d18bd0b660838039048a333215ec1ff19a909e6083827d199d03fe66c8107190d028e5e8827b17b1023e14b910f01d20b6414b80f91f36005c134910f01d2021403f808f0c96193c05182e1168208ea051c64f01f23e6c7be80e10579023e07c8f9b04d209e47be80e1014501fe047847900fe0bc423c80f904f203fc3ef42e19fb60cfc7e1408f811e0bd416cc47900fd0b3616c810119460b64122810719410b2e16682cb01c209a405142d99946043407e8bd303c22f42166c29705ca10ea165c29701f233d4079410d977e2f040f08bc280ff0adc075807700fe00c2042c297221e03a407c808506220a5c23c829704d2)) (q (ReplayFast.packedGroup 6 0x454006847d01aa0cd488b81771af501be23f805b08fe006c08d811900de016423e82d101aa01ec401828d0c9618ec31f80e316ea0082034c47f00ed006e0428639010a0dd4060847d00d2035403c805908fe006c0ae832b0152024416f40a982ee069409c814303be15d4128401b810a030423e806901aa01e423f80a9003630a415781ed167e050407f8c2c803702140608ae108fe01a404280c100b2006c048cb3f0005006e23e80d500f211fc231801b01222f32054c085018201a402c82cf023a006e1ba80c104a6006c0814091855e08bc203828b1671021623e8069010a035403c9002810b11fc018808500b211fc16f847d00d2205406a4085a1ee11fc02c847d00d2035403c815d065601ee002816104da05ec0d4882d0e0101a623f806900ef48fc001406988fe443c02c800300c30554036405b82aa000a02cc64302cd01561698187026e363a026c18705a635fc6c281f71af9001e01883cf0145000e0268003007a001400382970a6e0b4c4144007800a001c29b910f000a000c0038537052a00c4063804d005e01640da805480b309540eb81f4800f000c0638005005e001c0eb80558006031c0268005005e053c132405184c2016a003c04d000a000c017805103da09541c3800711a208d2028c04d000a000c017833d07a6053c777404d800a000c017803d00b2097c12c8297018e07d40eb910f04a9000e0028051000600b423e80552372498c03380610a0e01640e68073009a02a403481c3119a190c12b85b880d3141c0fe821b043a2b72030c00300aa46e4002802d08fa498c028806700c201dc18f806880ef08fc07f814f02fa36da034c00500a200b423e80670006015493191b900d208fc07f814f1e1d01a603080b300d20014028802d08fa019c001805524c6385c03b864306fa207c8c486db0a921a5c0a882e701a1019e1e99067251e019a030c0b300060154034802d08fa498c0288005036606bc1ea8061010a385c03b86db0d2e034203bc14f0496098c0b08241055601ea030c005031a000c02a91b9005a11f412a823f00ee02a40e9864306fa207c3238061038a0dcc06d812d02b50216042838102b102160428091113a07fc60140b3800601548dc8069005a11f402680a91c3638241c08e5280d3000c016847d00aa498c8dc80050a6e0b4c0c38da91ba236d46dd838101fd0156016847d00060014198854d05a6035429b805500b201e45fb405982de09b413140558d063da46bf8d8303c235f2026d10d023649d2016c00300a200b402682fd0caa196431f8448809b0154028804d02920c5c001800500b20cc40e7807680b300b446a404d805a2354911831700060014198854d00d100b602c800300a202cc7d182fd010200b41a385e9016e493c02640b7843e18fc14c402d800602cc7d1805901020c54186924f009a44347c0802d0a823a6c36086bf0cf218d2026c0510762001405481c3028a051c02681f31dc902a600280a900ed02ce00190f7000a061c169805905a235ea02cc00300a2001418b8331065e153402d82d30762016401881e31af2070c040c8cd0c32176202cc003000a15341978331062e187c014837300b201a41be876d0bb101a602883b100b60014034815d0386043a034c051000a0b4c03481c31af101a612a823f037a158c24282a901dd0166001837300a20cbc1d88331000a0b4c02d854d057e0d1c1a682e9062a233462c821701e235e46bb82830f9d015687b80038006488c028800500b2095411f81ed037a158c242866d010208bc02a80b680b30164002800300a201a2048ced515ba3bda034c0690122092c0f884e302c10246048848503a6158c1aa80e70cda0a44040816c8123223c06d81d280d3158c02a86db0d020244034824a812302cc0f88319012102ce2b18068812307c412082c103f604a2034c48504be053c26f87910f2a1d443a484071066084202cc0050006014491183b104c606ec0fa82c102fa0b6c128864306fa015436d825b0d02101c0f9814f0ec21d0c3a386d10dbe091c5d8845a8007001402c805b05a6061c0014059800a0244018910f04aa08fc91e81ec80a302cc02c82d1000a2e0c03480b300b6016407882d300a209541ae82af022101460f28f750eae047c11f8051045d03c60b08251164a05b2001c169000634da02cc0b300b62e0c002818705a60dec9118219067a016401881690006085c69d90e3045234e2059c0b300620da48878005170601a40648331028a0504078807684630f24111c4b5093d01de12a823f00ee0572078c147009a216a059c00501822bf40a6838b0a82049c08e891d028203c436086bb01c61a1434480b283d30b7c155821283c709543ad823e81f730a46ec8bdd044230e435180fb1881057e0f181e8816f06f40ae82a903da02dc6ec90c902be436483e90c50aea0a4c3368254806b00d4018421d848a08c40f08c031c1641a4701407f80fe3cda10dceeb1dee078478241fd9da63b540f08ed883d307a479841f9a08e44120f4cf4703fe31fa0f1c1e303ba08b463141e39e4e09cc63841d1809a07cc71340658cae019400f412190fe12dc009c5ab0242004c7e640399c9e30440cd8039048a395471687ff1c750706246857905ae0e9c2d5812100263f347e384fc8373301c1388c0e83632f9c1048be2834706c40d1827304e2) (ReplayFast.packedGroup 6 0x8c07080f901e6443c039800318421bd426d40239886004600880f900ba07b4002802f045648842e6815c802303e4002802f00220d7402e80cb01ad005e09881650092010c187400f830201fa003c047024d000e0038cf5000600342408017004643cc1a1800e8047001c67a800d007a005c14b8463004603845c1827f037a3e3c06c4023800e33d4006803d002e0a5c23180c700e203645c180e1165a3e3c7ba82130eae076200bc073000e33d400b800d0902008c29d83b1018e045401e864306fa00940f682c100650096003800d19ea098401e4023801a001c67a8017018e00f402880c2802f33d4006803d0c860df410c8c43231e03b4045807301b20b4c0178681062e028c13681a6801f18a428f4007801a001c23c800f036e03540c7800d000e0014012802e801f008c006800f000e11e406a8017004b13340bc814f0876061c6bf4023800e11e400780d500ea003407980e101122f22007c00d000e03cc007800508760284017400f806a001c2bd80250c6e1aec0068479001e008c0144035800e15ec01286370d761b0419f800d08f2003c1a48029006a24fc4b08569080e014c2c888510272026413a8fd9009a1c543a884830a6a0014836802f090a259a029c7071eea013600282ee806b00342318035127e01b44a74035801a008e23180e7080e3ff438c86df0046116a014c68112f625944a3803506b6099a012c463001a001c23c80250052101c002802f05de053c22e4029800e118c0068479039600964b280351ffa1c6436f845f0047053c00bc0050045003e0038fef0c9a192c007808b0bfa005c103400f800a001c5f08419000e11e406a800d005e05e4136800f0f9a360a007c00708f210ec0078fef0c9a02ba007c0071fde18ec23c802900a6003c026856d17c23fbc2bd848d0bbe148c072886d004a103c0e0800b0cfa0592026c0e1000e0034079843b012e00ba014c37b0432118c006800708f23fbc31b804d005200d420381cb014a447c4a74029a23e118c006800708f23fbc31b804d0ada18ec31f8be10af61dc4091836100aa259440889571ffa2ce4124856b0402026c0538719080a10243e780290dbe21b409e82c50586117c01785cb079501560e58800809b251c0e5893e806b039c4b2400f8ada14c48ab4007801a001c01a800f0daa0232007c00d090201343198007006a0dbc8d98b6b06d64284328863702722cbc1238317007a038402e800308c6003c2ba81c5007a0a5c59c840510da00bc03b8072801f003c16f404d806a003402c8006806b003401e8007052e00d488f8054806b036401e82970069001e006803d00ba000c231804d06fe018406c83a9000e01cc01e80050a6600bc03381ab062e16ea033c1d705bd0186026837f001a00f402e806b00ce037c0304067801a2e42026c00d007a0174231806724460574038804d0469019e006803d08c60364033911f01c23e3c085829080cf003401e805d02ba030c01e805d03da0a5c002822b01e901860308286806b00d41598261050d00d6180803504690186130815c80b300f491180b480ab003401e846301b20a840708f8f05220a94026c0752439003623e847f00aa2dcc0188059001a0134002806105a6061c0f28d790e2a1c2427581c303dd018602a805908fe000c026806080ab016423f800d00aa06f4001804d15f6057416d81ec80ab015423f847d001a118c0348003009a0014148816d00ce05842b384070c4a053c56e806f0eea108404c9049231a04e406a807784da48d2037cf750f0a1d8c241830301a901a623f8069050211fc23e800d000a019c037824b029e070c702406f801a11f423f800500ce0aac702814f09c607c2034cafb00050166887847f24460334026847d001a118c02c829100da05b202cc47d01aa11fc006846300b206fc20380e7039605dc31b90ff22e201a202cc47f2446033423e80d516e600340a48463049243dc02c806d880e029202cc70f04210156036847f001a11f402c8055009a0a4407c8095076201bc01886e90fee09ac65980d480df039c0df84070ace118c57d821300de03548c6811b0172092c0a7845b0efe1d44241830280df0c9c3e1406d88fe015400683b1009a016424d847d08c601b4117823302ba101c2b3862522aa09243f187eb1eea1de4056842115f60264055809f03da463406a91090e961e140bc817502e6122a036c04d08fe016423e800d03aa05b407585670c4a45540188c2f0fde2bec11c81e880d3053c1254055a446015423f8567001a118c0668149009a01a41568291080e039c03687070fc61ad47fe81cb22b21c5438c86370ea21b7c8b8865f0256116c04e824a80db3dd40f340698ace101c86a4055a44611fc23e80cd00d2015432d821080ab205402a406988fe11f400680cd02da06fc0348fa3042202f43fc406981aa205487b826a80b311fc0014055a21e0352026c8cd0c8e013423f805904ae000c002811700a9016623f82570a3e000a026c64306fa11fc001800d08fa0a6c2de86c10a92150402c82570c5a17842f184c90a3e013202cc37d0c862d92026c47d219e0df4321800d08fe4894033864f009900365c1800c803730143518c0c801b11f4006903521ca08545a085fd00121f7c068400d801a43dc006836d0036046c06e8392801b11fc034805900de01b400d806f08fe))) (q (q (ReplayFast.packedGroup 6 0x1f341e083bd0b5e10940274037802a0064854808b004200fc01b903f030a023c074403f80a6008400a805b0082012c01f807280b700640824059803242a401e802100ae061c1a2834f05e62c8c58a8b3501262cea008c1a300920c1c008403f80b200fc6698191033a08b46d8403f80b200fc669819317f208245f9405980de01646b7822d1ae10166037806d033235b2029c03d0042061a028c3d501050126032818904fa06646dc4047821a06640ca4043981e0824604403f98a631441048c56805300a405d4039801a381c70281dd1c05006e02f801a805300a40ee82711e3500d670a81dd1c2d00a678a82091e1d006e0068e91002f1fc432b40018036000400b815f00523f8c0119261008e00d2014c017005200e4116824500323d5a01cc0290002005c7a3826f0032060a014c00118e2005c63f82050306006c0af8029008e006493040298052008c00b8035975a00b2014c001002e057c00d8c7118fe08140c180191fc5006e00b8001003631c463f82091921006e00d8199045a3d4a00dcf5b049a3d1a00bc001002e006c0144013804e0114853804b097610c4212842d0aaa16bc0098133007e1262014ce3b049a395200dc001003604fc0108017006601e406a401b8052177400c801a8053393c00b8245000238ea00dc0330775005e006800118e2005c09f81631912006c34f8699192a397c014865d0be6135485492611846012c2eb8be9094e0b7433785b10f9500a672f805309aa00ba00dc017000204fc0b180330c06021a00bc00d000231c401e82a68027012c09987a724d100065a380010756004c0a58017008a009c019803d00a2076a00bc013000205ac0bf4013a51e01240058029004600e2005c03d251d000600580130036010c00090351d96005c1ea87d9006a374a00bd0351d96008c5a380171ebe09bc7ad842500d6397c02c90c3005e13646e94059968e01242aa84f50616374a000c0430002002a021c00b00263cfc02e928e80172d1c7168457009201ec02d800b00123f3440385ab077612f402c401b8026318c64885dd0bf600042a883be800317745a3928f0e4200241e08001084a006a009c01318c60054644818b18fe2d1c0218e5f035a01ac302910500f63f34004805a80d7008c21281f880870054644818b18fe005c5a380430046109481a8c3500d601242aa84f506162fea035c02f218613645fd40438c163f6481a823c802b00f40384013833238b4009804300ea115c5a3801500d612ec6b9819107aa372a03ac01303322d1c2788075214e0e12021ce2d0336004c0218049168e40d47628077033e01ee09086cc80ef01240cd819900f63d5a021d0c302ee373a009c19b0086004c25f8ec52186441403b40358616397a009c19b0332010c7ab8b47009201f401a848d0aaa109400983bf00160024403407d880640d4762804900f72d1c01184250aaa411c27a80779cbe0c2c6e7404383322d1c0218075802a01c427784f11cbe372c81a830b1d7d01c600c806b9faa0f4c2d5820a80870354021824e802b009c022842500d615542748fd507a60054163406f83622f92036c24d04122f92035c035008a12c2031c14f00c501a66c08d7f03ba35f2033c0b101a901965fa8bf104e22fe2031ce3b1c8201863588e3c80030974000405d80c6000202dc1710001016616b800080ab0e64000405390c60002028d0eb000101363ee8000809315e400040458b1a0002021c531000100fe2958000807b14a400040358ada0002019c479000100c62cc8000805b165c00040298b2a0002013c58f000100962b88000804715bc00040218a6a000200dcd4f000100662978000802f444c00040118022005c64182711925005e13e82731eb900467a08c6703323cd2002c00108f20352000c011007a003401a80010032001400b8127017e031406a802115da418c03c8c031802301c6058227004e006a010c019040e004401e800d0032049c00b80351f7a12e400f84370ca5005e00c8011007a00340924005800a016c0008017006a004401e800d0052032200cc0190002005c008803d001a00b400283c90d72033c010867123ca125c1a08347069a00fc35e8023008a03dc19686a700fa0d4406140218d7208c200cc001002200f4006802d07921ae40678675044500060008017006a03f4008803d001a00b4002815505a6061c1688073076201e45f68b411b3a0cdc107810e8003005c01a80fd002200f4006800500020454039802106ba043c00c8af5040641f443890c900c900661ae88e9008500060028011007a00340168017006a03f4064853315a20ce401280010031008600b8035002200f4006815d037a07b440691672192196200bc011007a0034016803106f6086419e9223221e00341e4820d06da1ae408b80cf00423f9c265848f069a005c2a086d7099100c6911803106f6086419e8035042e443c002818700e6205416f81f10066084a021c24b101a07c201ac011007a003446a8011007a0034040403385520422014c0c1029a049a000c011007a00040068029047606cc06940299bb208ec83480290066009c76c82211d4d00ce1128ed680533b4c1108ea2803304047ec80fb003209bc92f4025a1ca0092003c041000d00967de8b410225008e89091e70cb10046008910f00ba008c03980a300622ed41cd40238022) (ReplayFast.packedGroup 4 0x601b803d004203540008029001e002c01380251ed200460d181970372302a005c001007a3da400580450052003c000802101aa00f400c81db1676065c567400b801600a4007803d0002008406a8037220a10ac00d801080530f540004025807a00043db8e910042035400c80251d1e0682007c03d001e4a3c000400b80160002007c001006e00f400c800f009201140138b2303b5003e000803d1ed10006000800f006e01a401c80290042035401b889d06423c5a01cc0290002008406a8321007e385a014c001006e022c01e801900522acc0e88ab6805300840bd80d4800300dc000802901a10006006803d005e008401b869d0c9e02240008159029e0182007c037007a003c006802f0052034434e864f00c500a6006801f80420222007c021001e0224007803d025e003c01080d5006e022c00c80390052425400f8185009a00ec09d83cd1c2e105c44e803f83ba386201dcd671ac607746b24039801e00e470380370116008400c80831a9a425400f8107030a013401f4039801e00dc04580210032020c01c9095003e041c0c2804d070204ec6a581dd1a91007e01d902e801f003c01b801f0d2e192402a400f806e007c007869d026a1ac4000403f870204ea01bc059007a008400c8037002600fc01980d50d06068201fc027008a)) (q (ReplayFast.packedGroup 3 0x435180090016017c00b400980021a8c0048007800a00043518019001a001c00a8043045a066471c40078042001c039400d82ae1962003c00500021a8c32c8053003244e4002803d000e10ac6c0400b821a011c0dc40098106001601e80210032011401380051ed200cc7ea800903b607240e281c700ce3a3c00e4005801a00043518021000a007c06880570025001600680210112014c000869b00560034351803d004200bc0f58005053e09341bb4001800200cc000800b007a4a3c34b869d004600dc0458021005a1524225815316f6023c01a8e18801700dc005802100a201cc0088048801700dc01e8f690105) (ReplayFast.packedGroup 0 0x600c401e8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28412 : (runProg 6 (evenMask 217) (s28412,get4 s28412 0) p28412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h27 h39 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u29 (R u27 (R u15 Z1565 15) 27) 29)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28412 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,Z5109,Z927,Z927⟩,⟨Z1838,(R (R Z6780 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4172,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1148,Z5552,Z1148,Z1148⟩,⟨(R (R Z2078 u100 100) u103 103),Z6860,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2999,(R Z7509 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z359,(R Z4567 u100 100),Z359,Z359⟩,⟨(R u27 Z1363 27),Z6106,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2239,(R (R Z7075 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3432,(R Z7668 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z547,Z4854,Z547,Z547⟩,⟨Z1624,(R Z6470 u88 88),Z1624,Z1624⟩,⟨Z2452,(R (R Z7299 u16 16) u80 80),Z2452,Z2452⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z991 20),(R Z5152 u100 100),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1948,Z6800,Z1948,Z1948⟩,⟨(R u62 Z2742 62),(R (R Z7442 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z261,Z4350,Z261,Z261⟩,⟨(R Z1196 u88 88),Z5619,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,Z6892,Z2146,Z2146⟩,⟨(R u124 Z3094 124),(R Z7567 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4655,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1419 27),Z6222,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R Z2268 u60 60),Z7129,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3496,(R Z7711 u128 128),Z3496,Z3496⟩⟩,⟨⟨Z581,Z4912,Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6574,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z7325,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1007 20),Z5437,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1974,(R Z6822 u88 88),Z1974,Z1974⟩,⟨(R u120 Z2820 120),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z287,(R Z4432 u100 100),Z287,Z287⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5768 u100 100),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2183,(R Z6971 u88 88),Z2183,Z2183⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7611 u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z472,Z4755,Z472,Z472⟩,⟨(R u93 Z1485 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z7185,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3572,Z7757,Z3572,Z3572⟩⟩,⟨⟨(R Z616 u80 80),Z4973,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1762 u100 100),Z6722,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2517 113),Z7363,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R (R u39 Z2003 39) u47 47),Z6842,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2907 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4528,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1329,Z6014,Z1329,Z1329⟩,⟨(R Z2211 u47 47),Z7024,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3337,(R (R Z7642 u88 88) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z503,Z4815,Z503,Z503⟩,⟨(R u29 Z1506 29),Z6394,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z7237 u88 88) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3620,(R Z7852 u128 128),Z3620,Z3620⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z5024,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1822,Z6751,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4009 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),Z5118,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2617 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4319,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1154,Z5567,Z1154,Z1154⟩,⟨(R u45 Z2096 45),Z6864,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7521 u128 128),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z366,Z4594,Z366,Z366⟩,⟨(R u27 Z1374 27),Z6126,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2243,(R (R Z7080 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3452,(R (R Z7677 u88 88) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z562 u91 91),(R Z4863 u100 100),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1630 u16 16) u31 31),(R Z6486 u88 88),(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R (R Z2459 u16 16) u47 47),(R (R Z7303 u16 16) u80 80),(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4051,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z995 20),Z5173,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1956,(R Z6806 u88 88),Z1956,Z1956⟩,⟨(R u120 Z2763 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z265,Z4378,Z265,Z265⟩,⟨(R u20 Z1202 20),(R Z5708 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2156,(R (R Z6933 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7572 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1427 20),(R Z6246 u88 88),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2274 124),Z7138,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3531,Z7738,Z3531,Z3531⟩⟩,⟨⟨(R Z590 u16 16),Z4953,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6594,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7336 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5457,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1981 39),(R Z6826 u88 88),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2867 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨(R u93 Z1287 93),Z5802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6986,Z2187,Z2187⟩,⟨Z3318,(R Z7617 u128 128),Z3318,Z3318⟩⟩,⟨⟨Z478,Z4761,Z478,Z478⟩,⟨(R u93 Z1490 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4982,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1772 39),(R (R Z6733 u16 16) u80 80),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2521 113),Z7371,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4152 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5514,Z1114,Z1114⟩,⟨(R u39 Z2034 39),(R Z6847 u128 128),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2942 u125 125),(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z329,Z4532,Z329,Z329⟩,⟨Z1336,Z6046,Z1336,Z1336⟩,⟨Z2217,Z7054,Z2217,Z2217⟩,⟨Z3352,(R Z7646 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z508,Z4820,Z508,Z508⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6410,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),Z7246,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z5089,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1826,Z6759,Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z944 20) 27),(R Z5138 u100 100),(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1924,(R (R Z6788 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4332 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5601,Z1161,Z1161⟩,⟨(R u109 Z2116 109),Z6869,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),Z7532,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4599,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u27 Z1383 27) u31 31),Z6154,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨Z2249,Z7088,Z2249,Z2249⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩,⟨⟨Z567,Z4883,Z567,Z567⟩,⟨(R (R Z1655 u80 80) u128 128),Z6518,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),Z7307,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4066,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z999 20),Z5422,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1963,Z6811,Z1963,Z1963⟩,⟨(R u120 Z2773 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z275,Z4399,Z275,Z275⟩,⟨(R u20 Z1207 20),Z5718,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2164,(R (R Z6940 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u62 Z3169 62),Z7581,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1455 124),Z6270,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2281,(R Z7151 u128 128),Z2281,Z2281⟩,⟨Z3542,Z7743,Z3542,Z3542⟩⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨Z1735,Z6622,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z7344,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z5466 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1989 39),Z6830,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7472 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z295,Z4452,Z295,Z295⟩,⟨Z1310,Z5974,Z1310,Z1310⟩,⟨Z2192,Z6995,Z2192,Z2192⟩,⟨Z3323,(R Z7631 u128 128),Z3323,Z3323⟩⟩,⟨⟨Z488,Z4800,Z488,Z488⟩,⟨(R u93 Z1496 93),(R Z6354 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3594,(R Z7781 u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5003,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1811,Z6738,Z1811,Z1811⟩,⟨(R u49 Z2528 49),(R Z7382 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4162,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1120,Z5533,Z1120,Z1120⟩,⟨Z2041,Z6851,Z2041,Z2041⟩,⟨(R u124 Z2975 124),Z7495,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4536,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨Z2224,Z7060,Z2224,Z2224⟩,⟨Z3378,(R Z7654 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z512,Z4829,Z512,Z512⟩,⟨(R u93 Z1531 93),Z6430,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z7266,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5095,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,Z6769,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z5143,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,Z6793,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R Z1172 u31 31),(R Z5610 u100 100),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2133,(R Z6880 u128 128),Z2133,Z2133⟩,⟨(R u124 Z3087 124),(R Z7551 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z386,Z4604,Z386,Z386⟩,⟨(R u27 Z1414 27),Z6198,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2257,(R Z7107 u88 88),Z2257,Z2257⟩,⟨Z3464,Z7697,Z3464,Z3464⟩⟩,⟨⟨Z574,Z4907,Z574,Z574⟩,⟨Z1659,Z6546,Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u128 128),Z7314,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1003 20),Z5432,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1969,(R Z6818 u88 88),Z1969,Z1969⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7455 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z282,Z4426,Z282,Z282⟩,⟨Z1215,Z5733,Z1215,Z1215⟩,⟨Z2175,(R Z6947 u88 88),Z2175,Z2175⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7596 u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨(R u29 Z1470 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z7175,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩,⟨⟨Z611,Z4968,Z611,Z611⟩,⟨Z1756,Z6713,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z7354,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5475,Z1095,Z1095⟩,⟨(R (R u39 Z1998 39) u47 47),Z6836,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7477 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z299,Z4518,Z299,Z299⟩,⟨Z1321,Z5990,Z1321,Z1321⟩,⟨Z2199,Z7016,Z2199,Z2199⟩,⟨Z3327,(R Z7636 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z497,Z4806,Z497,Z497⟩,⟨(R u29 Z1502 29),Z6374,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3615,(R Z7802 u128 128),Z3615,Z3615⟩⟩,⟨⟨(R Z719 u80 80),(R Z5012 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1817 u103 103),Z6742,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4167,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1144 u88 88),(R Z5542 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2070 120),(R Z6855 u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2987 124),(R Z7501 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z353,(R Z4556 u100 100),Z353,Z353⟩,⟨Z1357,Z6078,Z1357,Z1357⟩,⟨Z2235,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2235,Z2235⟩,⟨Z3413,(R Z7660 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z519 15),(R Z4849 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1581 93),(R Z6454 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3675⟩,⟨⟨Z883,Z5104,Z883,Z883⟩,⟨Z1834,Z6773,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4006,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z930 u84 84),Z5110,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1840,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4314,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1149,Z5553,Z1149,Z1149⟩,⟨Z2083,Z6861,Z2083,Z2083⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7510 u88 88),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z360,(R Z4568 u100 100),Z360,Z360⟩,⟨(R u27 Z1368 27),(R (R Z6110 u16 16) u80 80),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2240,(R (R Z7076 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3433,(R Z7669 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4859 u100 100),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z6474 u88 88),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R Z2456 u47 47),(R (R Z7300 u16 16) u80 80),(R Z2456 u47 47),(R Z2456 u47 47)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z992 20),Z5158,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1949,Z6801,Z1949,Z1949⟩,⟨(R u62 Z2751 62),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z262,Z4351,Z262,Z262⟩,⟨(R Z1197 u88 88),Z5620,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,Z6894,Z2150,Z2150⟩,⟨(R u124 Z3098 124),(R Z7568 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4656,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R Z6234 u16 16) u80 80),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨Z2269,Z7130,Z2269,Z2269⟩,⟨Z3521,Z7733,Z3521,Z3521⟩⟩,⟨⟨Z585,Z4915,Z585,Z585⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6578,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2500 49),(R Z7332 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1008 20),Z5438,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1975,(R Z6823 u88 88),Z1975,Z1975⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7461 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z288,Z4434,Z288,Z288⟩,⟨(R u29 Z1260 29),(R Z5774 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2184,(R Z6975 u88 88),Z2184,Z2184⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7612,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z475,Z4757,Z475,Z475⟩,⟨(R u93 Z1486 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3574,Z7769,Z3574,Z3574⟩⟩,⟨⟨(R Z617 u80 80),Z4974,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1763,Z6724,Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z7364,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z5510,Z1107,Z1107⟩,⟨Z2030,Z6843,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4529,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R Z2212 u47 47),(R Z7026 u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3339,(R Z7643 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z504,(R Z4816 u100 100),Z504,Z504⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6398 u128 128),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7238,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3633⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5037,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1823,Z6755,Z1823,Z1823⟩,⟨(R u113 Z2554 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5120,Z934,Z934⟩,⟨(R u109 Z1905 109),(R (R Z6785 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4325,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1155,Z5572,Z1155,Z1155⟩,⟨Z2107,Z6866,Z2107,Z2107⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7522,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨Z369,Z4595,Z369,Z369⟩,⟨(R u27 Z1380 27),Z6130,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2244,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2244,Z2244⟩,⟨Z3454,(R (R Z7686 u88 88) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4869,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R (R Z1631 u16 16) u31 31),Z6494,(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R (R Z2460 u16 16) u47 47),(R (R Z7304 u16 16) u80 80),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z996 20),Z5178,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1957,Z6807,Z1957,Z1957⟩,⟨(R u120 Z2764 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z266,Z4379,Z266,Z266⟩,⟨Z1203,(R Z5710 u100 100),Z1203,Z1203⟩,⟨Z2158,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2158,Z2158⟩,⟨(R u124 Z3102 124),(R Z7575 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4736,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1430 20),Z6250,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2275,Z7139,Z2275,Z2275⟩,⟨Z3533,(R Z7740 u128 128),Z3533,Z3533⟩⟩,⟨⟨(R Z591 u16 16),Z4955,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z7337 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),Z5458,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1983 39),(R Z6827 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z292,Z4447,Z292,Z292⟩,⟨(R u93 Z1299 93),Z5838,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R Z6991 u128 128),Z2188,Z2188⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z481,Z4762,Z481,Z481⟩,⟨(R u93 Z1491 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3589,(R Z7775 u128 128),Z3589,Z3589⟩⟩,⟨⟨Z671,Z4985,Z671,Z671⟩,⟨(R u39 Z1782 39),Z6735,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2522,Z7372,Z2522,Z2522⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1116,Z5515,Z1116,Z1116⟩,⟨(R u39 Z2035 39),Z6848,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,(R Z7489 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z332,Z4533,Z332,Z332⟩,⟨Z1345,Z6050,Z1345,Z1345⟩,⟨Z2219,(R Z7056 u88 88),Z2219,Z2219⟩,⟨Z3359,(R (R Z7651 u88 88) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z509,Z4821,Z509,Z509⟩,⟨(R u93 Z1527 93),Z6414,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7249,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5091,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R (R Z6764 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z946 20),Z5139,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1934,(R (R Z6790 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4333,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5602,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6872,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3081 124),(R Z7538 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4600,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u27 Z1385 27) u31 31),Z6162,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨Z2251,(R Z7095 u88 88),Z2251,Z2251⟩,⟨Z3460,Z7690,Z3460,Z3460⟩⟩,⟨⟨Z568,Z4884,Z568,Z568⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6534,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2483 u80 80),(R Z7308 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1000 20),Z5424,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1965,Z6812,Z1965,Z1965⟩,⟨(R u120 Z2776 120),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z276,Z4402,Z276,Z276⟩,⟨Z1209,Z5719,Z1209,Z1209⟩,⟨Z2166,(R (R Z6941 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u62 Z3170 62),Z7582,(R u62 Z3170 62),(R u62 Z3170 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4741 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1458 124),Z6278,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2284 124),Z7152,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3543,Z7745,Z3543,Z3543⟩⟩,⟨⟨Z600,Z4960,Z600,Z600⟩,⟨Z1736,Z6630,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z7345,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z5467 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1990 39),Z6831,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z296,(R Z4514 u100 100),Z296,Z296⟩,⟨Z1311,Z5978,Z1311,Z1311⟩,⟨Z2193,(R Z7000 u128 128),Z2193,Z2193⟩,⟨Z3324,(R Z7633 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z489,Z4802,Z489,Z489⟩,⟨(R (R u93 Z1499 93) u125 125),Z6358,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3595,Z7782,Z3595,Z3595⟩⟩,⟨⟨(R Z696 u13 13),Z5005,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6739,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),Z7383,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4163,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1140,Z5535,Z1140,Z1140⟩,⟨Z2043,Z6852,Z2043,Z2043⟩,⟨(R u124 Z2976 124),Z7496,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4553 u100 100),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1354,Z6066,Z1354,Z1354⟩,⟨Z2229,(R Z7067 u128 128),Z2229,Z2229⟩,⟨Z3392,(R Z7655 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z513 15),Z4831,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1532 93),Z6434,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z7267,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5096,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,Z6770,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4025,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5148 u100 100),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1943,(R Z6794 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z255,Z4344,Z255,Z255⟩,⟨Z1193,(R Z5611 u100 100),Z1193,Z1193⟩,⟨Z2136,(R Z6882 u128 128),Z2136,Z2136⟩,⟨(R u124 Z3088 124),Z7552,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z392,Z4651,Z392,Z392⟩,⟨(R u27 (R u20 Z1415 20) 27),Z6202,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2260,(R Z7111 u88 88),Z2260,Z2260⟩,⟨Z3465,Z7699,Z3465,Z3465⟩⟩,⟨⟨Z575,Z4908,Z575,Z575⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7319 u128 128),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1004 20),(R Z5433 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1971,(R Z6819 u88 88),Z1971,Z1971⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7456 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z283,Z4427,Z283,Z283⟩,⟨(R u20 Z1218 20),Z5738,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2177,Z6953,Z2177,Z2177⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7604 u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z465,Z4746,Z465,Z465⟩,⟨(R u29 Z1477 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R Z7176 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3566,Z7749,Z3566,Z3566⟩⟩,⟨⟨(R Z612 u80 80),(R Z4969 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1759 u100 100),(R (R Z6716 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2514 113),Z7355,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,Z5476,Z1098,Z1098⟩,⟨(R (R u39 Z1999 39) u47 47),Z6839,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2893,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4519,Z300,Z300⟩,⟨Z1323,Z5994,Z1323,Z1323⟩,⟨Z2204,Z7017,Z2204,Z2204⟩,⟨Z3328,(R Z7637 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z498,Z4807,Z498,Z498⟩,⟨(R u29 Z1503 29),Z6378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R Z7215 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3616,Z7803,Z3616,Z3616⟩⟩,⟨⟨(R Z720 u80 80),(R Z5014 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1819,Z6744,Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩⟩,⟨⟨⟨Z163,Z4168,Z163,Z163⟩,⟨(R Z1145 u88 88),(R Z5544 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2071,Z6856,Z2071,Z2071⟩,⟨(R u124 Z2988 124),(R Z7503 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z354,(R Z4562 u100 100),Z354,Z354⟩,⟨Z1358,Z6082,Z1358,Z1358⟩,⟨Z2236,(R (R Z7072 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3417,(R Z7665 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z522 27),Z4850,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6458 u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3677⟩,⟨⟨(R u20 Z894 20),(R Z5105 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1835,Z6774,Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z931 u84 84),Z5116,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1871,(R (R Z6782 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4316,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1151,Z5554,Z1151,Z1151⟩,⟨(R u45 Z2084 45),(R Z6862 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7511 u88 88) u128 128),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z363,(R Z4571 u100 100),Z363,Z363⟩,⟨(R u27 Z1369 27),Z6118,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2241,(R (R Z7077 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3434,(R (R Z7672 u88 88) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R Z560 u79 79),(R Z4861 u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1628 u31 31),(R Z6478 u88 88),(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7301 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z993 20),Z5159,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1951,Z6803,Z1951,Z1951⟩,⟨(R u62 Z2754 62),(R (R Z7444 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z263,Z4352,Z263,Z263⟩,⟨(R Z1198 u88 88),Z5633,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R (R Z6902 u16 16) u80 80),Z2151,Z2151⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7570 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4675,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u20 Z1424 20),Z6238,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2271 124),Z7131,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3527,Z7735,Z3527,Z3527⟩⟩,⟨⟨(R Z586 u16 16),Z4916,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),(R Z7334 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1009 20),(R Z5454 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1976,(R Z6824 u88 88),Z1976,Z1976⟩,⟨(R u127 Z2828 127),(R (R Z7462 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z289,Z4442,Z289,Z289⟩,⟨(R u29 Z1261 29),Z5796,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2185,(R Z6976 u88 88),Z2185,Z2185⟩,⟨(R u62 Z3280 62),Z7613,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z476,(R Z4758 u100 100),Z476,Z476⟩,⟨(R u93 Z1487 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3575,Z7770,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4980,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1765,(R Z6730 u128 128),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z7367,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4150 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,(R Z5511 u100 100),Z1108,Z1108⟩,⟨(R u39 Z2031 39),Z6845,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4530,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1332,Z6034,Z1332,Z1332⟩,⟨(R Z2214 u47 47),(R (R Z7038 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3341,(R Z7644 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z506,Z4817,Z506,Z506⟩,⟨(R u29 Z1508 29),(R Z6402 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z7239,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z5042,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1824,Z6756,Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5121,Z936,Z936⟩,⟨(R u109 Z1906 109),(R (R Z6786 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,(R Z5598 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z6867,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3037 127),Z7524,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z372,Z4596,Z372,Z372⟩,⟨(R (R u27 Z1381 27) u31 31),Z6138,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2246,(R Z7083 u88 88),Z2246,Z2246⟩,⟨Z3455,(R (R Z7687 u88 88) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4870,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6498,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2466,(R (R Z7305 u16 16) u80 80),Z2466,Z2466⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z997 20),Z5418,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1961,Z6808,Z1961,Z1961⟩,⟨Z2770,(R (R Z7448 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z267,Z4386,Z267,Z267⟩,⟨Z1204,(R Z5711 u100 100),Z1204,Z1204⟩,⟨Z2159,(R (R Z6938 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7576 u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z4737,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1451,Z6258,Z1451,Z1451⟩,⟨(R u124 Z2278 124),Z7145,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3536,Z7741,Z3536,Z3536⟩⟩,⟨⟨Z593,(R Z4956 u100 100),Z593,Z593⟩,⟨Z1723,Z6610,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z7341 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,Z5459,Z1065,Z1065⟩,⟨(R u39 Z1984 39),(R (R Z6828 u88 88) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2872 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z293,Z4450,Z293,Z293⟩,⟨(R Z1304 u91 91),Z5954,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,⟨Z3320,(R Z7622 u128 128),Z3320,Z3320⟩⟩,⟨⟨Z483,Z4763,Z483,Z483⟩,⟨(R u93 Z1493 93),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3591,Z7776,Z3591,Z3591⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4986,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u39 Z1783 39),(R Z6736 u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),(R Z7376 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3843⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,⟨Z1117,Z5516,Z1117,Z1117⟩,⟨(R u39 Z2037 39),Z6849,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u62 Z2965 62),Z7490,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z347 u79 79),Z4534,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1347,(R Z6054 u88 88),Z1347,Z1347⟩,⟨Z2220,Z7057,Z2220,Z2220⟩,⟨Z3372,(R Z7652 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z510,Z4827,Z510,Z510⟩,⟨(R u93 Z1528 93),Z6418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z7257,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5092 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,(R Z6767 u88 88),Z1828,Z1828⟩,⟨Z2574,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2574,Z2574⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z5141,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1936,(R (R Z6791 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u49 Z2694 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u31 31),Z5603,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2122 109),Z6875,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3082 124),Z7546,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4602,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R Z6174 u16 16) u80 80),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2253,Z7100,Z2253,Z2253⟩,⟨Z3462,Z7691,Z3462,Z3462⟩⟩,⟨⟨Z569,Z4889,Z569,Z569⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6538,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7309,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1001 20),Z5425,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1967,Z6813,Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R (R Z7453 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z277,Z4403,Z277,Z277⟩,⟨(R u20 Z1212 20),Z5720,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2170,(R (R Z6944 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7587 u128 128),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4742,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z6294 u16 16) u80 80),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u124 Z2287 124),(R Z7157 u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3551,Z7746,Z3551,Z3551⟩⟩,⟨⟨Z601,Z4961,Z601,Z601⟩,⟨Z1737,Z6654,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z7346,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R Z5468 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1993 39),Z6832,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7474 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z297,(R Z4515 u100 100),Z297,Z297⟩,⟨Z1316,(R Z5982 u88 88),Z1316,Z1316⟩,⟨Z2197,Z7002,Z2197,Z2197⟩,⟨Z3325,(R Z7634 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z492,(R Z4803 u100 100),Z492,Z492⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7199 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3613,Z7797,Z3613,Z3613⟩⟩,⟨⟨Z714,Z5006,Z714,Z714⟩,⟨(R (R Z1813 u100 100) u103 103),Z6740,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),(R Z7394 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3849⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,⟨(R Z1142 u88 88),Z5536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2045,Z6853,Z2045,Z2045⟩,⟨Z2982,Z7498,Z2982,Z2982⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4554 u100 100),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨Z2230,(R (R Z7068 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3393,(R Z7657 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z517 15),Z4832,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u93 Z1534 93),Z6438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5097,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z6771,Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4026,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z988 u91 91),(R Z5150 u100 100),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1945,Z6795,Z1945,Z1945⟩,⟨(R Z2731 u125 125),(R (R Z7438 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z256,Z4348,Z256,Z256⟩,⟨Z1194,(R Z5612 u100 100),Z1194,Z1194⟩,⟨Z2139,(R (R Z6886 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u124 Z3092 124),(R Z7556 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4652,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1416 27),Z6206,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R Z2265 u60 60),Z7119,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3467,Z7705,Z3467,Z3467⟩⟩,⟨⟨Z579,Z4910,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),(R Z7320 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4082 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1005 20),Z5434,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1972,(R Z6820 u88 88),Z1972,Z1972⟩,⟨(R u120 Z2817 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z284,(R Z4430 u100 100),Z284,Z284⟩,⟨(R Z1225 u56 56),(R Z5754 u100 100),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2179,Z6954,Z2179,Z2179⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7605,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z466,Z4753,Z466,Z466⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R Z6310 u16 16) u80 80),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u45 Z2306 45),Z7177,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3569,(R Z7753 u128 128),Z3569,Z3569⟩⟩,⟨⟨(R Z613 u80 80),Z4970,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1760 u100 100),Z6720,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2515 113),Z7356,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,Z5488,Z1099,Z1099⟩,⟨(R (R u39 Z2001 39) u47 47),Z6840,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2895 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4520,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1327,Z5998,Z1327,Z1327⟩,⟨Z2209,(R Z7021 u128 128),Z2209,Z2209⟩,⟨Z3333,(R Z7640 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z500,Z4808,Z500,Z500⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6382,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7216,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3618,Z7806,Z3618,Z3618⟩⟩,⟨⟨(R Z721 u80 80),(R Z5016 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1820,Z6746,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3861⟩⟩,⟨⟨⟨Z172,Z4170,Z172,Z172⟩,⟨Z1146,(R Z5545 u100 100),Z1146,Z1146⟩,⟨(R u120 Z2072 120),Z6857,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2992,(R Z7505 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z356,(R Z4563 u100 100),Z356,Z356⟩,⟨Z1359,Z6086,Z1359,Z1359⟩,⟨Z2237,(R (R Z7073 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3418,(R (R Z7666 u88 88) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4852,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6462 u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7297 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3680⟩,⟨⟨Z908,Z5106,Z908,Z908⟩,⟨Z1836,(R Z6778 u128 128),Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z5117 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4318,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1152,Z5566,Z1152,Z1152⟩,⟨(R u45 Z2095 45),Z6863,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3028 124),Z7516,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z365,(R Z4572 u100 100),Z365,Z365⟩,⟨(R u27 Z1370 27),(R Z6122 u88 88),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2242,(R (R Z7078 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3451,(R Z7675 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z4862 u100 100),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨(R (R Z1629 u16 16) u31 31),(R Z6482 u88 88),(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z7302 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3706⟩⟩,⟨⟨⟨Z35,Z4050,Z35,Z35⟩,⟨(R u20 Z994 20),Z5160,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1954,(R Z6805 u128 128),Z1954,Z1954⟩,⟨(R Z2757 u56 56),(R (R Z7445 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z264,Z4369,Z264,Z264⟩,⟨(R Z1199 u88 88),Z5638,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,(R (R Z6932 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7571 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4676,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1425,Z6242,Z1425,Z1425⟩,⟨Z2272,Z7137,Z2272,Z2272⟩,⟨Z3528,Z7736,Z3528,Z3528⟩⟩,⟨⟨(R Z588 u16 16),Z4952,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2504 49),(R Z7335 u88 88),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5455,Z1042,Z1042⟩,⟨(R u39 Z1978 39),(R Z6825 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u127 Z2831 127),(R (R Z7463 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z290,Z4443,Z290,Z290⟩,⟨(R u93 Z1286 93),Z5797,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z6984,Z2186,Z2186⟩,⟨Z3317,Z7614,Z3317,Z3317⟩⟩,⟨⟨Z477,Z4759,Z477,Z477⟩,⟨(R u93 Z1489 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3577,Z7771,Z3577,Z3577⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4981 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1770 39),Z6732,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2520 113),(R Z7369 u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4151 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z5512,Z1111,Z1111⟩,⟨(R u39 Z2032 39),Z6846,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4531,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1333,(R (R Z6042 u16 16) u80 80),Z1333,Z1333⟩,⟨(R Z2215 u47 47),(R (R Z7053 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3351,(R Z7645 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z507,Z4819,Z507,Z507⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6406,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7240,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3637⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z5088,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1825,Z6758,Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z5122,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R Z1920 u103 103),(R (R Z6787 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4327,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1160,Z5599,Z1160,Z1160⟩,⟨(R u109 Z2115 109),(R Z6868 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3042 127),(R Z7530 u128 128),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z374 u16 16),Z4597,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R u27 Z1382 27) u31 31),Z6146,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨Z2247,Z7084,Z2247,Z2247⟩,⟨Z3456,Z7688,Z3456,Z3456⟩⟩,⟨⟨Z565,Z4871,Z565,Z565⟩,⟨(R (R Z1654 u88 88) u128 128),Z6502,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2472,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2472,Z2472⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z998 20),Z5420,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1962,Z6810,Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z270,Z4395,Z270,Z270⟩,⟨(R u20 Z1206 20),(R Z5712 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2161,(R (R Z6939 u16 16) u80 80),Z2161,Z2161⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7577 u88 88) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),Z6262,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2280 124),Z7146,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3540,Z7742,Z3540,Z3540⟩⟩,⟨⟨Z595,Z4957,Z595,Z595⟩,⟨Z1734,Z6614,Z1734,Z1734⟩,⟨(R u113 Z2508 113),(R (R Z7342 u88 88) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z5464 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),Z6829,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2878 120),(R (R Z7469 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z294,Z4451,Z294,Z294⟩,⟨Z1307,(R (R Z5970 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2191,Z6994,Z2191,Z2191⟩,⟨Z3321,(R Z7629 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z486,Z4799,Z486,Z486⟩,⟨(R u93 Z1494 93),Z6350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3593,Z7777,Z3593,Z3593⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5002 u100 100),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1789,Z6737,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z7378,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3845⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,⟨Z1119,(R Z5532 u100 100),Z1119,Z1119⟩,⟨(R u39 Z2039 39),Z6850,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2970 u60 60),Z7494,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4535,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1348,Z6058,Z1348,Z1348⟩,⟨Z2223,Z7059,Z2223,Z2223⟩,⟨Z3375,(R Z7653 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z511,(R Z4828 u100 100),Z511,Z511⟩,⟨(R u93 Z1529 93),Z6426,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z7259,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5093,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1829,Z6768,Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z5142,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1937,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨(R Z1170 u31 31),(R Z5608 u100 100),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u109 Z2128 109),(R Z6877 u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3086 124),Z7548,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z380,Z4603,Z380,Z380⟩,⟨Z1413,Z6182,Z1413,Z1413⟩,⟨Z2255,(R Z7106 u128 128),Z2255,Z2255⟩,⟨Z3463,(R Z7696 u128 128),Z3463,Z3463⟩⟩,⟨⟨Z573,Z4906,Z573,Z573⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6542,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7313,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1002 20),Z5426,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1968,(R Z6817 u128 128),Z1968,Z1968⟩,⟨Z2787,(R (R Z7454 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z281,Z4404,Z281,Z281⟩,⟨(R u20 Z1213 20),Z5732,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2171,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2171,Z2171⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7590,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z455,Z4744,Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2290 u100 100),(R (R Z7173 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3563,(R Z7747 u128 128),Z3563,Z3563⟩⟩,⟨⟨Z605,Z4966,Z605,Z605⟩,⟨Z1755,Z6658,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z7353,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5474,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),Z6833,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7476 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z298,(R Z4516 u100 100),Z298,Z298⟩,⟨Z1317,Z5986,Z1317,Z1317⟩,⟨Z2198,Z7009,Z2198,Z2198⟩,⟨Z3326,(R Z7635 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z496,Z4804,Z496,Z496⟩,⟨(R u29 Z1501 29),Z6366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z7200 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3614,Z7798,Z3614,Z3614⟩⟩,⟨⟨(R Z718 u80 80),Z5007,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6741,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4166,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1143 u88 88),Z5537,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,Z6854,Z2048,Z2048⟩,⟨(R u124 Z2986 124),(R Z7500 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4555 u100 100),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,Z6074,Z1356,Z1356⟩,⟨Z2232,(R (R Z7069 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3395,(R (R Z7659 u88 88) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4833,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R Z1552 u126 126),(R Z6450 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2364 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5102,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z6772,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4027,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z990 20),(R Z5151 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1946,Z6799,Z1946,Z1946⟩,⟨Z2734,(R (R Z7439 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z257,Z4349,Z257,Z257⟩,⟨(R Z1195 u88 88),Z5618,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2145,Z6891,Z2145,Z2145⟩,⟨(R u124 Z3093 124),(R Z7565 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4654,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6210,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R Z2266 u60 60),Z7128,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3489,Z7706,Z3489,Z3489⟩⟩,⟨⟨Z580,(R Z4911 u100 100),Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z7321,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4084 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1006 20),Z5436,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1973,(R Z6821 u88 88),Z1973,Z1973⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7459 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z285,(R Z4431 u100 100),Z285,Z285⟩,⟨Z1254,(R Z5756 u100 100),Z1254,Z1254⟩,⟨Z2180,(R Z6959 u88 88),Z2180,Z2180⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7607,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z471,Z4754,Z471,Z471⟩,⟨(R u93 Z1484 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z7180,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3570,Z7754,Z3570,Z3570⟩⟩,⟨⟨(R Z614 u80 80),Z4972,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1761 u100 100),Z6721,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2516 113),(R Z7361 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z5489,Z1102,Z1102⟩,⟨(R (R u39 Z2002 39) u47 47),Z6841,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2901 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4527,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1328,Z6006,Z1328,Z1328⟩,⟨(R Z2210 u47 47),Z7022,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3335,(R Z7641 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z501,Z4813,Z501,Z501⟩,⟨(R u29 Z1505 29),Z6386,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z7231 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3619,Z7818,Z3619,Z3619⟩⟩,⟨⟨Z722,Z5023,Z722,Z722⟩,⟨Z1821,(R (R Z6749 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩⟩,⟨⟨⟨Z178,Z4171,Z178,Z178⟩,⟨(R Z1147 u88 88),(R Z5546 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2076 120),Z6858,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2997 u126 126),(R Z7506 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z357,(R Z4564 u100 100),Z357,Z357⟩,⟨(R u27 Z1362 27),Z6090,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2238,(R (R Z7074 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3420,(R Z7667 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z542,Z4853,Z542,Z542⟩,⟨Z1606,(R Z6466 u88 88),Z1606,Z1606⟩,⟨Z2435,(R (R Z7298 u16 16) u80 80),Z2435,Z2435⟩,Z3682⟩,⟨⟨Z926,Z5108,Z926,Z926⟩,⟨Z1837,(R (R Z6779 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28412 ok28412)
